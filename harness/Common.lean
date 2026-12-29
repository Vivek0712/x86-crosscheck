import Lean.Data.Json

/-!
# Shared interface of the Kraken / Rattle cross-check

This file imports neither model. Each model is wrapped by an adapter of type `Model`:
from (bytes, state) to a decoded text and the SET of outcomes the model allows.
RULES.md says how an adapter must build that set. The group theorems at the end say what a result
of `classify` means.
-/

namespace XCheck

/-! ## State -/

/-- Registers are indexed by their hardware number. -/
def regNames : List String :=
  ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
   "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

structure Flags where
  cf : Bool
  pf : Bool
  af : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Bit 0 is CF, then PF, AF, ZF, SF, OF. Kraken's `NondetSupportingType StatusFlags` has the same order. -/
def Flags.index (f : Flags) : Nat :=
  f.cf.toNat + 2 * f.pf.toNat + 4 * f.af.toNat + 8 * f.zf.toNat + 16 * f.sf.toNat + 32 * f.of.toNat

def Flags.ofIndex (i : Nat) : Flags :=
  ⟨i.testBit 0, i.testBit 1, i.testBit 2, i.testBit 3, i.testBit 4, i.testBit 5⟩

/-- One mapped page of 4096 bytes. A byte that `over` does not list holds `fill`. -/
structure Page where
  /-- The address divided by 4096. -/
  number : UInt64
  readable : Bool := true
  writable : Bool := true
  executable : Bool := false
  fill : UInt8 := 0
  over : List (UInt64 × UInt8) := []
  deriving DecidableEq, Repr, Inhabited

/-- Memory is a finite list of pages with distinct numbers. Every other address is unmapped. -/
abbrev Mem := List Page

def Mem.page? (m : Mem) (a : UInt64) : Option Page := m.find? (·.number == a / 4096)

/-- The byte at `a`, or `none` if `a` is unmapped. Permissions are not looked at. -/
def Mem.byte? (m : Mem) (a : UInt64) : Option UInt8 :=
  (m.page? a).map fun p => (p.over.lookup a).getD p.fill

structure State where
  regs : Vector UInt64 16
  rip : UInt64
  flags : Flags
  df : Bool := false
  mem : Mem
  deriving DecidableEq, Repr

/-! ## Outcomes -/

/-- All of an end state but the six status flags. -/
structure Core where
  regs : Vector UInt64 16
  rip : UInt64
  df : Bool
  /-- The bytes whose value differs from the start state, by rising address, each address once. -/
  changed : List (UInt64 × UInt8)
  /-- Everything the model holds outside the shared state is as it was, and so is which bytes are mapped. -/
  frameKept : Bool := true
  deriving DecidableEq, Repr

/-- Normal end states that differ in the status flags only. Bit `i` of `flags` says that
`Flags.ofIndex i` is allowed, so a set of flag values is exact and needs no list. -/
structure Next where
  core : Core
  flags : BitVec 64
  deriving DecidableEq, Repr

inductive Fault where
  | divide
  /-- A data or stack address that is unmapped, not permitted or not canonical. -/
  | memory
  | other (name : String)
  deriving DecidableEq, Repr

def Fault.text : Fault → String
  | .divide => "divide"
  | .memory => "memory"
  | .other n => "other:" ++ n

/-- The set of outcomes that a model allows. -/
structure Outcomes where
  nexts : List Next := []
  faults : List Fault := []
  /-- False if the search left out some path (stuck, sampled, over budget). -/
  complete : Bool := true
  deriving DecidableEq, Repr

inductive Skip where
  /-- The model says `unimplemented`, `stuck` or has no meaning for it. -/
  | unimplemented
  | undecodable
  /-- An open value too wide to list, or too many paths. -/
  | tooWide
  /-- The state breaks a condition of RULES.md. -/
  | outsideRules
  | syscall
  /-- Set by `compare` for an empty or incomplete set. -/
  | emptySet
  | incomplete
  deriving DecidableEq, Repr

def Skip.text (s : Skip) : String := ((toString (repr s)).splitOn ".").getLastD ""

inductive Result where
  | allowed (o : Outcomes)
  | notCompared (why : Skip) (note : String := "")
  deriving DecidableEq, Repr

structure Reply where
  /-- In the normal form of RULES.md, or `none` if the model cannot decode the bytes. -/
  decoded : Option String
  length : Nat := 0
  result : Result
  deriving Repr

/-- What an adapter provides. The instruction is at the front of the bytes and at `rip`. -/
abbrev Model := List UInt8 → State → Reply

/-! ## Building sets -/

def flagBit (f : Flags) : BitVec 64 := BitVec.twoPow 64 f.index

/-- The bytes of `writes` (oldest first) that change `before`, as `Core.changed` wants them. -/
def changedBytes (before : Mem) (writes : List (UInt64 × UInt8)) : List (UInt64 × UInt8) :=
  let last := writes.foldl (fun acc w => w :: acc.filter (·.1 != w.1)) []
  (last.filter fun w => before.byte? w.1 != some w.2).mergeSort fun a b => a.1 ≤ b.1

def addNext (c : Core) (f : BitVec 64) : List Next → List Next
  | [] => [⟨c, f⟩]
  | n :: rest => if n.core = c then ⟨c, n.flags ||| f⟩ :: rest else n :: addNext c f rest

def Outcomes.addState (o : Outcomes) (c : Core) (f : Flags) : Outcomes :=
  { o with nexts := addNext c (flagBit f) o.nexts }

def Outcomes.addFault (o : Outcomes) (f : Fault) : Outcomes :=
  if o.faults.contains f then o else { o with faults := f :: o.faults }

/-! ## Comparing sets -/

/-- `o` allows the end state `c` with the flags of index `i`. -/
def Outcomes.Allows (o : Outcomes) (c : Core) (i : Nat) : Prop :=
  ∃ n ∈ o.nexts, n.core = c ∧ n.flags.getLsbD i = true

def Outcomes.isEmpty (o : Outcomes) : Bool := o.faults.isEmpty && o.nexts.all (·.flags == 0#64)

/-- All flag values that go with `c`. -/
def flagsFor (c : Core) : List Next → BitVec 64
  | [] => 0#64
  | n :: rest => if n.core = c then n.flags ||| flagsFor c rest else flagsFor c rest

def nextsWithin (a b : Outcomes) : Bool :=
  a.nexts.all fun n => n.flags &&& ~~~(flagsFor n.core b.nexts) == 0#64

def faultsWithin (a b : Outcomes) : Bool := a.faults.all b.faults.contains

def within (a b : Outcomes) : Bool := nextsWithin a b && faultsWithin a b

/-- Kraken's `Effects.All post` is `False` as soon as one branch is a fault: it refuses the state. -/
def Outcomes.refuses (o : Outcomes) : Bool := !o.faults.isEmpty

inductive Group where
  | same
  | krakenAllowsMore
  | rattleAllowsMore
  | conflict
  | notCompared (why : Skip)
  deriving DecidableEq, Repr

def Group.text : Group → String
  | .same => "same"
  | .krakenAllowsMore => "kraken-allows-more"
  | .rattleAllowsMore => "rattle-allows-more"
  | .conflict => "conflict"
  | .notCompared _ => "not-compared"

/-- The group of two outcome sets. RULES.md, section 7, says the same in words. -/
def classify (kraken rattle : Outcomes) : Group :=
  if !kraken.complete then .notCompared .incomplete
  else if kraken.isEmpty || rattle.isEmpty then .notCompared .emptySet
  else if kraken.refuses then
    if !rattle.complete then .notCompared .incomplete
    else if within kraken rattle && within rattle kraken then .same else .krakenAllowsMore
  else if within rattle kraken then
    if !rattle.complete then .notCompared .incomplete
    else if within kraken rattle then .same else .krakenAllowsMore
  else if within kraken rattle then .rattleAllowsMore
  else .conflict

def compare (k r : Result) : Group :=
  match k, r with
  | .notCompared why _, _ => .notCompared why
  | _, .notCompared why _ => .notCompared why
  | .allowed k, .allowed r => classify k r

/-- Details that the group alone does not show. -/
def tagsOf (k r : Reply) : List String :=
  let sets := match k.result, r.result with
    | .allowed a, .allowed b =>
      (if a.refuses then
        (if within a b && within b a then ["both-fault"] else ["kraken-refuses"]) else []) ++
      (if a.nexts.any (!·.core.frameKept) then ["kraken-frame"] else []) ++
      (if b.nexts.any (!·.core.frameKept) then ["rattle-frame"] else []) ++
      (if b.complete then [] else ["rattle-incomplete"])
    | _, _ => []
  sets ++ (if k.decoded.isSome && r.decoded.isSome &&
    (k.decoded != r.decoded || k.length != r.length) then ["decode-differs"] else [])

/-! ## What a group means -/

theorem flagsFor_getLsbD (c : Core) (i : Nat) (l : List Next) :
    (flagsFor c l).getLsbD i = true ↔ ∃ n ∈ l, n.core = c ∧ n.flags.getLsbD i = true := by
  induction l with
  | nil => simp [flagsFor]
  | cons n rest ih =>
    unfold flagsFor
    split
    · next h => simp [ih, h]
    · next h => simp [ih, h]

/-- The check on flag masks is exactly set inclusion. -/
theorem nextsWithin_iff (a b : Outcomes) :
    nextsWithin a b = true ↔ ∀ c i, a.Allows c i → b.Allows c i := by
  have key : ∀ x y : BitVec 64,
      (x &&& ~~~y = 0#64) ↔ ∀ i, x.getLsbD i = true → y.getLsbD i = true := by
    intro x y
    constructor
    · intro h i hx
      have hi : i < 64 := BitVec.lt_of_getLsbD hx
      have := congrArg (fun z => z.getLsbD i) h
      simpa [hx, hi] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := h i
      cases hx : x.getLsbD i <;> simp_all
  simp only [nextsWithin, List.all_eq_true, beq_iff_eq, key, flagsFor_getLsbD, Outcomes.Allows]
  constructor
  · rintro h c i ⟨n, hn, rfl, hf⟩
    exact h n hn i hf
  · intro h n hn i hf
    exact h n.core i ⟨n, hn, rfl, hf⟩

theorem faultsWithin_iff (a b : Outcomes) :
    faultsWithin a b = true ↔ ∀ f ∈ a.faults, f ∈ b.faults := by
  simp [faultsWithin]

/-- No hole: in the groups `same` and `krakenAllowsMore`, Kraken refuses the state or allows every
outcome that Rattle allows, and Rattle's set was complete. -/
theorem no_hole {k r : Outcomes}
    (h : classify k r = .same ∨ classify k r = .krakenAllowsMore) :
    r.complete = true ∧ (k.refuses = true ∨
      ((∀ c i, r.Allows c i → k.Allows c i) ∧ ∀ f ∈ r.faults, f ∈ k.faults)) := by
  unfold classify at h
  repeat' split at h
  all_goals simp_all [within, nextsWithin_iff, faultsWithin_iff]

/-- `same` is equality of the two sets, and never of empty or incomplete ones. -/
theorem same_sets {k r : Outcomes} (h : classify k r = .same) :
    (k.complete = true ∧ r.complete = true ∧ k.isEmpty = false ∧ r.isEmpty = false) ∧
      (∀ c i, k.Allows c i ↔ r.Allows c i) ∧ ∀ f, f ∈ k.faults ↔ f ∈ r.faults := by
  unfold classify at h
  repeat' split at h
  all_goals simp_all [within, nextsWithin_iff, faultsWithin_iff]
  all_goals exact ⟨fun c i => ⟨by simp_all, by simp_all⟩, fun f => ⟨by simp_all, by simp_all⟩⟩

/-! ## Output, one JSON object on a line -/

open Lean (Json toJson)

def hex (x : UInt64) : String := "0x" ++ String.ofList (Nat.toDigits 16 x.toNat)

def hexBytes (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def regsJson (r : Vector UInt64 16) : Json :=
  Json.mkObj ((regNames.zip r.toList).map fun x => (x.1, Json.str (hex x.2)))

def bytesJson (l : List (UInt64 × UInt8)) : Json :=
  .arr (l.map fun x => Json.arr #[.str (hex x.1), toJson x.2.toNat]).toArray

def Page.toJson (p : Page) : Json := Json.mkObj
  [("base", .str (hex (p.number * 4096))),
   ("perm", .str ((if p.readable then "r" else "-") ++ (if p.writable then "w" else "-") ++
     (if p.executable then "x" else "-"))),
   ("fill", Lean.toJson p.fill.toNat), ("over", bytesJson p.over)]

def State.toJson (s : State) : Json := Json.mkObj
  [("regs", regsJson s.regs), ("rip", .str (hex s.rip)), ("flags", Lean.toJson s.flags.index),
   ("df", .bool s.df), ("mem", .arr (s.mem.map Page.toJson).toArray)]

def Outcomes.toJson (o : Outcomes) : Json := Json.mkObj
  [("nexts", .arr (o.nexts.map fun n => Json.mkObj
      [("regs", regsJson n.core.regs), ("rip", .str (hex n.core.rip)), ("df", .bool n.core.df),
       ("changed", bytesJson n.core.changed), ("frame", .bool n.core.frameKept),
       ("flagset", .str (hex (UInt64.ofBitVec n.flags)))]).toArray),
   ("faults", .arr (o.faults.map (Json.str ·.text)).toArray), ("complete", .bool o.complete)]

def Result.toJson : Result → Json
  | .allowed o => o.toJson
  | .notCompared why note => Json.mkObj [("skip", .str why.text), ("note", .str note)]

structure Case where
  form : String
  /-- "intel" or "amd". -/
  profile : String
  /-- One of the strata of RULES.md, section 6. -/
  stratum : String
  seed : Nat
  number : Nat
  bytes : List UInt8
  state : State

/-- The line for one case. The state and both sets are written out unless the group is `same`,
where the seed and the number are enough to make the case again. -/
def line (c : Case) (k r : Reply) (moreTags : List String := []) : String :=
  let g := compare k.result r.result
  let short := [("v", toJson 1), ("form", .str c.form), ("profile", .str c.profile),
    ("stratum", .str c.stratum), ("seed", toJson c.seed), ("case", toJson c.number),
    ("bytes", .str (hexBytes c.bytes)), ("group", .str g.text),
    ("why", match g with | .notCompared w => .str w.text | _ => .null),
    ("tags", toJson (tagsOf k r ++ moreTags)),
    ("ktext", toJson k.decoded), ("rtext", toJson r.decoded)]
  let long := if g = .same then [] else
    [("state", c.state.toJson), ("kraken", k.result.toJson), ("rattle", r.result.toJson)]
  (Json.mkObj (short ++ long)).compress

/-! ## Small checks -/

section Checks

private def core0 : Core := ⟨.replicate 16 0, 3, false, [], true⟩
private def core1 : Core := { core0 with rip := 4 }
private def one (c : Core) (m : BitVec 64) : Outcomes := { nexts := [⟨c, m⟩] }
private def fault (f : Fault) : Outcomes := { faults := [f] }

#guard (List.range 64).all fun i => (Flags.ofIndex i).index == i
#guard classify (one core0 1) (one core0 1) == .same
-- The order and the grouping of the list do not matter.
#guard classify { nexts := [⟨core0, 1⟩, ⟨core1, 1⟩, ⟨core0, 2⟩] } { nexts := [⟨core1, 1⟩, ⟨core0, 3⟩] } == .same
#guard classify (one core0 3) (one core0 1) == .krakenAllowsMore
#guard classify (one core0 1) (one core0 3) == .rattleAllowsMore
#guard classify (one core0 1) (one core0 2) == .conflict
#guard classify (one core0 1) (one core1 1) == .conflict
#guard classify (one core0 1) (one { core0 with frameKept := false } 1) == .conflict
#guard classify (one core0 1) (fault .memory) == .conflict
#guard classify (one core0 1) { one core0 1 with faults := [.memory] } == .rattleAllowsMore
#guard classify (fault .divide) (fault .divide) == .same
#guard classify (fault .divide) (fault .memory) == .krakenAllowsMore
#guard classify (fault .memory) (one core0 1) == .krakenAllowsMore
-- Empty, stuck and incomplete sets are never `same`.
#guard classify {} {} == .notCompared .emptySet
#guard classify (one core0 0) (one core0 0) == .notCompared .emptySet
#guard classify (one core0 1) { one core0 1 with complete := false } == .notCompared .incomplete
#guard classify { one core0 1 with complete := false } (one core0 1) == .notCompared .incomplete
#guard compare (.notCompared .unimplemented) (.notCompared .unimplemented) == .notCompared .unimplemented
-- A hole found on part of the paths is still reported.
#guard classify (one core0 1) { one core0 2 with complete := false } == .conflict
#guard (({} : Outcomes).addState core0 (.ofIndex 0) |>.addState core0 (.ofIndex 5)).nexts == [⟨core0, 33⟩]

private def page : Page := { number := 1, fill := 7, over := [(0x1002, 9)] }
#guard Mem.byte? [page] 0x1002 == some 9 && Mem.byte? [page] 0x1fff == some 7 && Mem.byte? [page] 0x2000 == none
-- The last write counts, a write of the old value does not, and the order is by address.
#guard changedBytes [page] [(0x1005, 1), (0x1002, 9), (0x1001, 4), (0x1005, 2)] == [(0x1001, 4), (0x1005, 2)]

private def case0 : Case :=
  ⟨"addq r64,r64", "intel", "main", 1, 0, [0x48, 0x01, 0xd8],
    ⟨.replicate 16 0, 0, .ofIndex 0, false, [page]⟩⟩
#guard (Json.parse (line case0 ⟨some "a", 3, .allowed (one core0 1)⟩ ⟨some "b", 3, .allowed (one core0 2)⟩)).toOption.any
  fun j => (j.getObjValAs? String "group").toOption == some "conflict"
    && (j.getObjValAs? String "bytes").toOption == some "4801d8"

end Checks

end XCheck
