import RunLib

/-!
# Runs every planted error of notes/PLANTED.tsv on the same cases

For each case: both models unchanged, then again with one error on at a time. The changed copies of the models hold all
errors of the kinds K, R and D, each asleep until `withPlanted n` wakes it for one call; the call also says how often
the error acted. Errors of the kinds O and F are made here, in the outcome sets.

usage: planted [--fast] [--base] CASES.jsonl    one JSON object on a line for each case:
  base: groups of the unchanged run (Intel, AMD): s same, k kraken-allows-more, r rattle-allows-more, c conflict, n not-compared
  hit:  for each error that acted: the two groups, and 1 if the decoded text or length differs
--fast reads back only the memory that Kraken's path asked to write. --base leaves the errors out (for timing).
-/

open Lean (Json toJson)

namespace XCheck.Planted

instance : Nonempty Reply := ⟨⟨none, 0, .notCompared .undecodable⟩⟩

/-- Runs `f` with error `n` on, in this thread, and counts how often it acted. planted/planted.c -/
@[extern "xcheck_with_planted"] opaque withPlanted {α : Type} [Nonempty α] (n : UInt32) (f : Unit → α) : α × UInt32 :=
  (f (), 0)

set_option compiler.extract_closed false

/-! ## Errors in an outcome set -/

def onNexts (o : Outcomes) (f : Next → Option Next) : Option Outcomes :=
  if o.nexts.any fun n => (f n).isSome then some { o with nexts := o.nexts.map fun n => (f n).getD n } else none

def onCore (o : Outcomes) (f : Core → Option Core) : Option Outcomes :=
  onNexts o fun n => (f n.core).map fun c => { n with core := c }

def bits (m : BitVec 64) : List Nat := (List.range 64).filter m.getLsbD
def mask (l : List Nat) : BitVec 64 := l.foldl (fun m i => m ||| BitVec.twoPow 64 i) 0#64

def setReg (r : Vector UInt64 16) (i : Nat) (v : UInt64) : Vector UInt64 16 := r.setIfInBounds (i % 16) v
def getReg (r : Vector UInt64 16) (i : Nat) : UInt64 := r[i % 16]!

def changedReg (s : State) (c : Core) : Option Nat := (List.range 16).find? fun i => getReg c.regs i != getReg s.regs i

def keepUpper (s : State) (c : Core) (r : Vector UInt64 16) (i : Nat) : Vector UInt64 16 :=
  setReg r i ((getReg s.regs i >>> 32 <<< 32) ||| getReg c.regs i)

/-- Kinds 1 to 11 are O..01 to O..11; 21 to 24 are F.-reg, F.-byte, F.-rip, F.-flag. -/
def spoil (kind : Nat) (s : State) (length : Nat) (o : Outcomes) : Option Outcomes :=
  match kind with
  | 1 => onCore o fun c => (changedReg s c).map fun i =>
      { c with regs := setReg (setReg c.regs i (getReg s.regs i)) (i + 1) (getReg c.regs i) }
  | 2 => onCore o fun c =>
      let l := (List.range 16).filter fun i =>
        getReg c.regs i != getReg s.regs i && getReg c.regs i < 0x100000000 && getReg s.regs i ≥ 0x100000000
      if l.isEmpty then none else some { c with regs := l.foldl (keepUpper s c) c.regs }
  | 3 => onNexts o fun n => some { n with flags := mask ((bits n.flags).map (· ^^^ 16)) }
  | 4 => onNexts o fun n =>
      let (one, zero) := (bits n.flags).partition (·.testBit 2)
      if one.isEmpty || zero.isEmpty then none else some { n with flags := mask zero }
  | 5 => onNexts o fun n => match bits n.flags with
      | _ :: b :: rest => some { n with flags := mask (b :: rest) }
      | _ => none
  | 6 => onNexts o fun n => ((List.range 64).find? fun i => !n.flags.getLsbD i).map fun i =>
      { n with flags := n.flags ||| BitVec.twoPow 64 i }
  | 7 => onCore o fun c => match c.changed with
      | (a, b) :: rest => some { c with changed := (a + 1, b) :: rest }
      | [] => none
  | 8 => if o.faults.isEmpty then none else
      some { o with faults := [], nexts := [⟨⟨s.regs, s.rip + UInt64.ofNat length, s.df, [], true⟩, flagBit s.flags⟩] }
  | 9 => if o.faults.isEmpty then none else some { o with faults := o.faults.map fun
      | .divide => .memory | .memory => .divide | f => f }
  | 10 => onCore o fun c => some { c with frameKept := false }
  | 11 => onCore o fun c => some { c with rip := c.rip + 1 }
  | 21 => onCore o fun c =>
      let i := (changedReg s c).getD 0
      some { c with regs := setReg c.regs i (getReg c.regs i ^^^ 1) }
  | 22 => onCore o fun c => match c.changed with
      | (a, b) :: rest => some { c with changed := if s.mem.byte? a == some (b ^^^ 1) then rest else (a, b ^^^ 1) :: rest }
      | [] => none
  | 23 => onCore o fun c => some { c with rip := c.rip ^^^ 1 }
  | 24 => onNexts o fun n =>
      let l := bits n.flags
      let fixed := (List.range 6).find? fun f => l.all (·.testBit f) || l.all (!·.testBit f)
      fixed.map fun f => { n with flags := mask (l.map (· ^^^ 2 ^ f)) }
  | _ => none

def two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def outputKinds (side : String) : List (Nat × String) :=
  ((List.range 11).map fun i => (i + 1, s!"O{side}{two (i + 1)}")) ++
    [(21, s!"F{side}-reg"), (22, s!"F{side}-byte"), (23, s!"F{side}-rip"), (24, s!"F{side}-flag")]

def krakenErrors : List (UInt32 × String) :=
  ((List.range 21).map fun i => (UInt32.ofNat (i + 1), s!"K{two (i + 1)}")) ++
    ((List.range 5).map fun i => (UInt32.ofNat (201 + i), s!"D{two (i + 1)}"))

def rattleErrors : List (UInt32 × String) :=
  ((List.range 17).map fun i => (UInt32.ofNat (101 + i), s!"R{two (i + 1)}")) ++
    ((List.range 4).map fun i => (UInt32.ofNat (206 + i), s!"D{two (i + 6)}"))

/-! ## One case -/

def letter (k r : Reply) : String :=
  match compare k.result r.result with
  | .same => "s" | .krakenAllowsMore => "k" | .rattleAllowsMore => "r" | .conflict => "c" | .notCompared _ => "n"

def differs (k r : Reply) : Nat := if (tagsOf k r).contains "decode-differs" then 1 else 0

structure Options where
  fast : Bool := false
  base : Bool := false

def runCase (o : Options) (c : Case) : String :=
  let pages := KrakenSide.load c.state.mem
  let sh : Rattle.Shapes := if c.stratum == "shape" then .free (c.seed * 1000003 + c.number) else .fixed
  let kraken (full : Bool) (_ : Unit) := KrakenSide.run full pages c.bytes c.state
  let rattle (v : X86.Vendor) (_ : Unit) := (Rattle.rattleFull v sh c.bytes c.state).1
  let k := kraken (!o.fast) ()
  let i := rattle .intel ()
  let a := rattle .amd ()
  let entry (name : String) (k1 k2 i a : Reply) := (name, Json.arr
    #[.str (letter k1 i), .str (letter k2 a), toJson (max (differs k1 i) (differs k2 a))])
  let spoiled (r : Reply) (kind : Nat) : Option Reply := match r.result with
    | .allowed x => (spoil kind c.state r.length x).map fun y => { r with result := .allowed y }
    | _ => none
  let hits := if o.base then [] else
    (krakenErrors.filterMap fun (n, name) =>
      -- The quick run says whether the error acts at all; only then is all of memory read back.
      if (withPlanted n (kraken false)).2 == 0 then none else
        let k' := (withPlanted n (kraken (!o.fast))).1
        some (entry name k' k' i a)) ++
    (rattleErrors.filterMap fun (n, name) =>
      let (i', x) := withPlanted n (rattle .intel)
      let (a', y) := withPlanted n (rattle .amd)
      if x == 0 && y == 0 then none else some (entry name k k i' a')) ++
    ((outputKinds "K").filterMap fun (kind, name) => (spoiled k kind).map fun k' => entry name k' k' i a) ++
    ((outputKinds "R").filterMap fun (kind, name) =>
      match spoiled i kind, spoiled a kind with
      | none, none => none
      | i', a' => some (entry name k k (i'.getD i) (a'.getD a)))
  (Json.mkObj [("case", toJson c.number), ("form", .str c.form), ("stratum", .str c.stratum),
    ("bytes", .str (hexBytes c.bytes)), ("base", .arr #[.str (letter k i), .str (letter k a), toJson (max (differs k i) (differs k a))]),
    ("hit", Json.mkObj hits)]).compress

partial def loop (o : Options) (input : IO.FS.Stream) (number : Nat) : IO Unit := do
  let (lines, number, ended) ← Run.nextLines input 256 number #[]
  let tasks := lines.map fun (k, l) => Task.spawn fun _ =>
    match Json.parse l >>= Run.readCase with
    | .ok c => runCase o c
    | .error e => (Json.mkObj [("error", .str e), ("line", toJson k)]).compress
  for t in tasks do IO.println t.get
  unless ended do loop o input number

end XCheck.Planted

def main (args : List String) : IO UInt32 := do
  let o : XCheck.Planted.Options := { fast := args.contains "--fast", base := args.contains "--base" }
  match args.filter (!·.startsWith "--") with
  | [f] =>
    XCheck.Planted.loop o (.ofHandle (← IO.FS.Handle.mk f .read)) 0
    return 0
  | _ => IO.eprintln "usage: planted [--fast] [--base] CASES.jsonl"; return 2
