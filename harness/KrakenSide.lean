import Common
import DoppioDecode
import Kraken.X64.OmniSemantics

/-!
# Kraken's side of the cross-check

`XCheck.kraken : Model` gives the set of outcomes that Kraken, as Doppio uses it, allows for one instruction.

* The bytes are read by Doppio's decoder (`Doppio.Bytes.decode`) on at most 15 bytes, as in `File.fetch`.
* The meaning is `Instr.interp` with no labels, as in `step` of `Doppio/Headline/Process.lean`. A conditional jump
  follows the rule written there.
* `leaves` lists the ends of the `Effects` tree. `leaves_exact` proves that the list is complete: Doppio's
  `Effects.All post` holds exactly when no leaf is a fault and `post` holds of every end state in the list.

What is not proved, only tested (`KrakenSideTest.lean`): the translation between `XCheck.State` and Kraken's
`MachineData`, the comparison of memory before and after, and the printed text.
-/

namespace XCheck.KrakenSide

open Kraken.X64
open Kraken (NondetSupportingType require_access)
open Doppio.Bytes (Decoded decode)

/-- As in `Doppio/Headline/Process.lean`. -/
@[reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

abbrev E := Kraken.X64.Effects

/-! ## The effects of one decoded instruction -/

/-- The meaning that `Doppio.step` gives to a decoded instruction at `pc`; `next` is the address after it. -/
def effects (d : Decoded) (s : MachineData) (pc next : Int64) : E :=
  letI := noLabels
  match d with
  | .syscall => .unimplemented "syscall"
  | .jcc cc distance => .done ⟨s, if cc.interp s.status then next + distance else next⟩
  | .instr i => i.interp s ⟨pc, next⟩ (fun data => .done ⟨data, next⟩) (fun target data => .done ⟨data, target⟩)

/-- The operations that Doppio's decoder can give, less 16-bit `bswap`, whose result Kraken leaves open over a
whole register. -/
def coveredOp {w : Width} : Operation w → Bool
  | .bswap _ => w == .W32 || w == .W64
  | .mov .. | .movsx .. | .movzx .. | .push _ | .pop _ | .setcc .. | .cmovcc .. | .lea .. | .add .. | .adc ..
  | .inc _ | .dec _ | .neg _ | .sub .. | .sbb .. | .cmp .. | .mul _ | .imul .. | .div _ | .test .. | .and ..
  | .not _ | .or .. | .xor .. | .shl .. | .shr .. | .sar .. | .bsr .. | .xchg .. | .jmp _ | .call _ | .ret
  | .prefetch .. => true
  | _ => false

def covered : Decoded → Bool
  | .syscall => false
  | .jcc .. => true
  | .instr (.regular _ _ op) => coveredOp op
  | .instr (.avx ..) => false

/-! ## The leaves of the tree -/

/-- Addresses `lo` to `hi - 1`. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

inductive Leaf where
  /-- An end state, and the spans that the path asked to write. -/
  | done (m : MachineState) (writes : List Span)
  | fault (f : Fault)
  | unimplemented (msg : String)

def hasUndefined {D : Type} : Kraken.Effects D → Bool
  | @Kraken.Effects.undefined _ _ _ _ => true
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok => hasUndefined (ok ())
  | _ => false

/-- The hashes to try at an open value (RULES.md, section 4): both truth values if another open value follows, else
all 64 values of the status flags, which include both truth values. -/
def hashes (more : Bool) : List UInt64 := if more then [0, 1] else (List.range 64).map UInt64.ofNat

def leaves (ws : List Span) : E → List Leaf
  | .done m => [.done m ws]
  | .unimplemented msg => [.unimplemented msg]
  | .gp_unaligned .. => [.fault (.other "gp_unaligned")]
  | .divide_error => [.fault .divide]
  | .unaligned_sp .. => [.fault (.other "unaligned_sp")]
  | .nonmem_load .. | .nonmem_store .. | .nonmem_rmw .. => [.fault .memory]
  | @Kraken.Effects.undefined _ _ inst cont =>
    (hashes (hasUndefined (cont (inst.from_hash 0)))).flatMap fun h => leaves ws (cont (inst.from_hash h))
  | .require_read_access _ ok => leaves ws (ok ())
  | .require_write_access r ok => leaves (⟨r.lower.val, r.upper.val⟩ :: ws) (ok ())
  | .require_exec_access _ ok => leaves ws (ok ())

/-! ## The leaves are all outcomes -/

/-- What `Effects.All post` says of one leaf. -/
def Leaf.Holds (post : MachineState → Prop) : Leaf → Prop
  | .done m _ => post m
  | _ => False

/-- Every open value has one of two forms: {0, 1} reaches all its values, or 0 to 63 does and no open value follows. -/
def Listable : E → Prop
  | @Kraken.Effects.undefined _ α inst cont =>
    ((∀ v : α, ∃ h ∈ hashes true, inst.from_hash h = v) ∧ ∀ v, Listable (cont v)) ∨
    ((∀ v : α, ∃ h ∈ hashes false, inst.from_hash h = v) ∧
      ∀ v, hasUndefined (cont v) = false ∧ Listable (cont v))
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok => Listable (ok ())
  | _ => True

theorem hashes_mono {h : UInt64} (hh : h ∈ hashes true) (b : Bool) : h ∈ hashes b := by
  cases b
  · simp only [hashes, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> decide
  · exact hh

theorem all_iff_leaves (post : MachineState → Prop) (e : E) (ok : Listable e) (ws : List Span) :
    e.All post ↔ ∀ l ∈ leaves ws e, l.Holds post := by
  induction e generalizing ws with
  | undefined cont ih =>
    simp only [Kraken.Effects.All, leaves, List.mem_flatMap]
    constructor
    · rintro h l ⟨x, _, hl⟩
      have good : ∀ v, Listable (cont v) := by
        rcases ok with ⟨_, g⟩ | ⟨_, g⟩
        · exact g
        · exact fun v => (g v).2
      exact (ih _ (good _) ws).1 (h _) l hl
    · intro h v
      rcases ok with ⟨c, g⟩ | ⟨c, g⟩
      · obtain ⟨x, hx, rfl⟩ := c v
        exact (ih _ (g _) ws).2 fun l hl => h l ⟨x, hashes_mono hx _, hl⟩
      · obtain ⟨x, hx, rfl⟩ := c v
        refine (ih _ (g _).2 ws).2 fun l hl => h l ⟨x, ?_, hl⟩
        rw [(g _).1]; exact hx
  | require_read_access _ _ ih => exact ih () ok ws
  | require_write_access r _ ih => exact ih () ok _
  | require_exec_access _ _ ih => exact ih () ok ws
  | _ => simp [Kraken.Effects.All, leaves, Leaf.Holds]

theorem bool_listed (v : Bool) : ∃ h ∈ hashes true, NondetSupportingType.from_hash h = v := by
  cases v
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

theorem flags_listed (v : StatusFlags) : ∃ h ∈ hashes false, NondetSupportingType.from_hash h = v := by
  obtain ⟨a, b, c, d, e, f⟩ := v
  refine ⟨UInt64.ofNat (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat), ?_, ?_⟩ <;>
    revert a b c d e f <;> decide

theorem listable_bool {cont : Bool → E} (h : ∀ v, Listable (cont v)) : Listable (.undefined cont) :=
  .inl ⟨bool_listed, h⟩

theorem listable_flags {cont : StatusFlags → E} (h : ∀ v, hasUndefined (cont v) = false ∧ Listable (cont v)) :
    Listable (.undefined cont) := .inr ⟨flags_listed, h⟩

theorem listable_load {s : MachineData} {a : BitVec 64} {w : Width} {ret : w.type → MachineData → E}
    (h : ∀ v s, Listable (ret v s)) : Listable (s.load a w ret) := by
  unfold MachineData.load require_access
  dsimp only
  split <;> simp only [Listable] <;> split <;> simp_all [Listable]

theorem listable_store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type} {ret : MachineData → E}
    (h : ∀ s, Listable (ret s)) : Listable (s.store a v ret) := by
  unfold MachineData.store require_access
  dsimp only
  split <;> simp only [Listable] <;> split <;> simp_all [Listable]

theorem listable_rmw {s : MachineData} {a : BitVec 64} {w : Width} {op : w.type → Option w.type}
    {ret : w.type → MachineData → E} (h : ∀ v s, Listable (ret v s)) : Listable (s.rmw a w op ret) := by
  unfold MachineData.rmw Kraken.Effects.rmw require_access
  dsimp only
  split <;> simp only [Listable] <;> split <;> (try split) <;> simp_all [Listable]

section
variable [Kraken.Labels] [AddressSize]

theorem listable_rm {w : Width} {o : RegOrMem w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → E} (h : ∀ v s, Listable (ret v s)) : Listable (o.interp s p ret) := by
  cases o
  · exact h _ _
  · exact listable_load h

theorem listable_operand {w : Width} {o : Operand w} {s : MachineData} {p : Std.Rco Int64}
    {ret : w.type → MachineData → E} (h : ∀ v s, Listable (ret v s)) : Listable (o.interp s p ret) := by
  cases o
  · exact listable_rm h
  · exact h _ _

theorem listable_target {o : RelRegOrMem} {s : MachineData} {p : Std.Rco Int64}
    {ret : BitVec 64 → MachineData → E} (h : ∀ v s, Listable (ret v s)) : Listable (o.interp s p ret) := by
  cases o
  · exact h _ _
  · exact h _ _
  · exact listable_load h

theorem listable_set {w : Width} {d : Dst w} {s : MachineData} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → E} (h : ∀ s, Listable (ret s)) : Listable (s.set d v p ret) := by
  cases d
  · exact h _
  · exact listable_store h

end

/-- Every operation that the adapter runs has only open values that `hashes` lists. -/
theorem listable_op [Kraken.Labels] [AddressSize] {w : Width} (op : Operation w) (c : coveredOp op = true)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → E) (jmp : Int64 → MachineData → E)
    (hn : ∀ s, Listable (next s)) (hu : ∀ s, hasUndefined (next s) = false)
    (hj : ∀ t s, Listable (jmp t s)) : Listable (op.interp p s next jmp) := by
  cases op <;> first | (exact absurd c Bool.false_ne_true) | skip
  case bswap r => cases w <;> first | exact absurd c Bool.false_ne_true | exact hn _
  all_goals
    simp only [Operation.interp]
    repeat' first
      | exact hn _
      | exact hj _ _
      | trivial
      | exact listable_flags fun _ => ⟨hu _, hn _⟩
      | refine listable_bool fun _ => ?_
      | refine listable_operand fun _ _ => ?_
      | refine listable_rm fun _ _ => ?_
      | refine listable_target fun _ _ => ?_
      | refine listable_set fun _ => ?_
      | refine listable_load fun _ _ => ?_
      | refine listable_store fun _ => ?_
      | refine listable_rmw fun _ _ => ?_
      | split

theorem listable_effects (d : Decoded) (c : covered d = true) (s : MachineData) (pc next : Int64) :
    Listable (effects d s pc next) := by
  cases d with
  | syscall => exact absurd c Bool.false_ne_true
  | jcc cc distance => exact True.intro
  | instr i =>
    cases i with
    | avx => exact absurd c Bool.false_ne_true
    | regular a w op =>
      unfold effects
      dsimp only
      unfold Instr.interp
      exact @listable_op noLabels ⟨a⟩ w op c _ _ _ _ (fun _ => True.intro) (fun _ => rfl) (fun _ _ => True.intro)

/-- **The list of leaves is exactly Kraken's set of outcomes, as `Doppio.step` uses it.** -/
theorem leaves_exact (d : Decoded) (c : covered d = true) (s : MachineData) (pc next : Int64)
    (post : MachineState → Prop) :
    (effects d s pc next).All post ↔ ∀ l ∈ leaves [] (effects d s pc next), l.Holds post :=
  all_iff_leaves post _ (listable_effects d c s pc next) []

/-! ## The shared state as Kraken's state -/

/-- Kraken's registers in the order of the hardware numbers. -/
def regsOut (r : Reg64s) : Vector UInt64 16 :=
  #v[r.rax, r.rcx, r.rdx, r.rbx, r.rsp, r.rbp, r.rsi, r.rdi, r.r8, r.r9, r.r10, r.r11, r.r12, r.r13, r.r14, r.r15]

def regsIn (v : Vector UInt64 16) : Reg64s :=
  { rax := v[0], rcx := v[1], rdx := v[2], rbx := v[3], rsp := v[4], rbp := v[5], rsi := v[6], rdi := v[7],
    r8 := v[8], r9 := v[9], r10 := v[10], r11 := v[11], r12 := v[12], r13 := v[13], r14 := v[14], r15 := v[15] }

theorem regsIn_regsOut (r : Reg64s) : regsIn (regsOut r) = r := rfl

theorem regsOut_regsIn (v : Vector UInt64 16) : regsOut (regsIn v) = v := by
  apply Vector.ext
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- Vector registers that are not zero, so that a write of zero to one of them is seen. -/
def vectors : RegZmms :=
  RegZmms.mk
    (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) (z 15)
    (z 16) (z 17) (z 18) (z 19) (z 20) (z 21) (z 22) (z 23) (z 24) (z 25) (z 26) (z 27) (z 28) (z 29) (z 30) (z 31)
where z (n : Nat) : ZmmValue := BitVec.ofNat 512 (2 ^ 512 - 1 - n)

/-- The page as 4096 bytes. The first entry of `over` for an address counts, as in `Mem.byte?`. -/
def pageBytes (p : Page) : ByteArray :=
  p.over.foldr (fun (a, b) bs => if a / 4096 == p.number then bs.set! (a % 4096).toNat b else bs)
    ⟨Array.replicate 4096 p.fill⟩

/-- Address of byte `i` of page `n`. -/
@[inline] def key (n : UInt64) (i : Nat) : UInt64 := n * 4096 + UInt64.ofNat i

/-- Shared memory made ready: Kraken's map, and the pages by rising number with their bytes. -/
structure Loaded where
  dmem : DataMem
  pages : List (UInt64 × ByteArray)

def load (m : Mem) : Loaded :=
  let pages := (m.map fun p => (p.number, pageBytes p)).mergeSort fun a b => a.1 ≤ b.1
  let dmem := pages.foldl (init := Std.ExtHashMap.emptyWithCapacity (4096 * m.length)) fun (d : DataMem) (n, bs) =>
    Nat.fold 4096 (fun i _ d => d.insert (key n i).toBitVec (bs.get! i)) d
  ⟨dmem, pages⟩

def Loaded.byte? (l : Loaded) (a : UInt64) : Option UInt8 :=
  (l.pages.find? (·.1 == a / 4096)).map fun p => p.2.get! (a % 4096).toNat

/-- Every mapped byte read back: the changed bytes by rising address, and whether exactly the same addresses are
mapped. -/
def readBack (l : Loaded) (after : DataMem) : List (UInt64 × UInt8) × Bool :=
  let (changed, kept) := l.pages.foldl (init := (#[], true)) fun acc (n, bs) =>
    Nat.fold 4096 (init := acc) fun i _ (changed, kept) =>
      match after.get? (key n i).toBitVec with
      | none => (changed, false)
      | some b => (if b == bs.get! i then changed else changed.push (key n i, b), kept)
  (changed.toList, kept && after.size == l.dmem.size)

/-- The shortcut: only the bytes in the spans that the path asked to write, and the number of mapped bytes. -/
def readSpans (l : Loaded) (after : DataMem) (ws : List Span) : List (UInt64 × UInt8) × Bool :=
  let addrs := (ws.flatMap fun s => (List.range (s.hi - s.lo)).map fun i => UInt64.ofNat (s.lo + i)).eraseDups
  let changed := addrs.filterMap fun a =>
    match after.get? a.toBitVec with
    | some b => if l.byte? a == some b then none else some (a, b)
    | none => none
  (changed.mergeSort fun a b => a.1 ≤ b.1, after.size == l.dmem.size)

def flagsOut (f : StatusFlags) : Flags := ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩
def flagsIn (f : Flags) : StatusFlags := ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩

def start (s : State) (l : Loaded) : MachineData :=
  { regs := regsIn s.regs, zmms := vectors, status := flagsIn s.flags, df := s.df, dmem := l.dmem }

def core (full : Bool) (l : Loaded) (m : MachineState) (ws : List Span) : Core :=
  let (changed, kept) := if full then readBack l m.data.dmem else readSpans l m.data.dmem ws
  { regs := regsOut m.data.regs, rip := m.pc.toUInt64, df := m.data.df, changed,
    frameKept := kept && m.data.zmms == vectors }

def gather (full : Bool) (l : Loaded) (ls : List Leaf) : Result :=
  match ls.findSome? (fun | .unimplemented msg => some msg | _ => none) with
  | some msg => .notCompared .unimplemented msg
  | none => .allowed <| ls.foldl (init := {}) fun o leaf =>
    match leaf with
    | .done m ws => o.addState (core full l m ws) (flagsOut m.data.status)
    | .fault f => o.addFault f
    | .unimplemented _ => o

/-! ## The decoded text (RULES.md, section 8, and notes/TEXT-FORM.md) -/

def number : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def regText {w : Width} : Reg w → String
  | .ah => "ah" | .bh => "bh" | .ch => "ch" | .dh => "dh"
  | .low r .W64 => regNames[number r]!
  | .low r .W32 => if number r < 8 then "e" ++ two r else regNames[number r]! ++ "d"
  | .low r .W16 => if number r < 8 then two r else regNames[number r]! ++ "w"
  | .low r .W8 =>
    if number r < 4 then ["al", "cl", "dl", "bl"][number r]!
    else if number r < 8 then two r ++ "l" else regNames[number r]! ++ "b"
where two (r : Reg64) : String := ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"][number r]!

def constText (w : Width) : ConstExpr → String
  | .int64 i => hex (UInt64.ofNat (i.toBitVec.toNat % 2 ^ w.bits))
  | _ => "?"

def relText : ConstExpr → String
  | .int64 i => s!"rel={i.toInt}"
  | _ => "rel=?"

def addrText (a : AddrExpr) : String :=
  let base := match a.base with
    | some (.reg r) => regNames[number r]!
    | some .rip => "rip"
    | none => ""
  let idx := match a.idx with
    | some ⟨r, c⟩ => (if base == "" then "" else "+") ++ s!"{regNames[number r]!}*{c.bytes}"
    | none => ""
  let front := base ++ idx
  let disp := match a.disp with
    | .int64 d =>
      if front == "" then toString d.toInt
      else if d.toInt == 0 then "" else if d.toInt < 0 then toString d.toInt else s!"+{d.toInt}"
    | _ => "+?"
  s!"[{front}{disp}]"

def rmText {w : Width} : RegOrMem w → String
  | .reg r => regText r
  | .mem a => addrText a

def opText {w : Width} : Operand w → String
  | .regOrMem m => rmText m
  | .imm v => constText w v

def countText : ShiftCountExpr → String
  | .cl => "cl"
  | .imm8 v => constText .W8 v

def targetText : RelRegOrMem → String
  | .rel c => relText c
  | .reg r => regText r
  | .mem a => addrText a

def condText : CondCode → String
  | .o => "o" | .no => "no" | .c => "c" | .nc => "nc" | .z => "z" | .nz => "nz" | .be => "be" | .a => "a"
  | .s => "s" | .ns => "ns" | .p => "p" | .np => "np" | .l => "l" | .ge => "ge" | .le => "le" | .g => "g"

def operationText {w : Width} (op : Operation w) : String :=
  let two (n a b : String) := s!"{n}.{w.bits} {a}, {b}"
  let one (n a : String) := s!"{n}.{w.bits} {a}"
  match op with
  | .mov d s => two "mov" (rmText d) (opText s)
  | .movsx (w' := v) d s => s!"movsx.{w.bits}.{v.bits} {rmText d}, {rmText s}"
  | .movzx (w' := v) d s => s!"movzx.{w.bits}.{v.bits} {rmText d}, {rmText s}"
  | .push s => one "push" (opText s)
  | .pop d => one "pop" (rmText d)
  | .setcc cc d => one ("set" ++ condText cc) (rmText d)
  | .cmovcc cc d s => two ("cmov" ++ condText cc) (regText d) (rmText s)
  | .lea d a => two "lea" (regText d) (addrText a)
  | .add d s => two "add" (rmText d) (opText s)
  | .adc d s => two "adc" (rmText d) (opText s)
  | .sub d s => two "sub" (rmText d) (opText s)
  | .sbb d s => two "sbb" (rmText d) (opText s)
  | .cmp a b => two "cmp" (rmText a) (opText b)
  | .test a b => two "test" (rmText a) (opText b)
  | .and d s => two "and" (rmText d) (opText s)
  | .or d s => two "or" (rmText d) (opText s)
  | .xor d s => two "xor" (rmText d) (opText s)
  | .inc d => one "inc" (rmText d)
  | .dec d => one "dec" (rmText d)
  | .neg d => one "neg" (rmText d)
  | .not d => one "not" (rmText d)
  | .mul s => one "mul" (rmText s)
  | .div s => one "div" (rmText s)
  | .imul none a b => two "imul" (rmText a) (opText b)
  | .imul (some d) a b => two "imul" (rmText d) s!"{rmText a}, {opText b}"
  | .shl d c => two "shl" (rmText d) (countText c)
  | .shr d c => two "shr" (rmText d) (countText c)
  | .sar d c => two "sar" (rmText d) (countText c)
  | .bswap r => one "bswap" (regText r)
  | .bsr d s => two "bsr" (regText d) (rmText s)
  | .xchg (.reg a) b =>
    if number b.base < number a.base || (number b.base == number a.base && b.offset < a.offset)
    then two "xchg" (regText b) (regText a) else two "xchg" (regText a) (regText b)
  | .xchg (.mem a) b => two "xchg" (addrText a) (regText b)
  | .jmp t => "jmp " ++ targetText t
  | .call t => "call " ++ targetText t
  | .ret => "ret"
  | .prefetch .t0 a => "prefetcht0 " ++ addrText a
  | _ => "?"

def text : Decoded → String
  | .syscall => "syscall"
  | .jcc cc d => s!"j{condText cc} rel={d.toInt}"
  | .instr (.regular _ _ op) => operationText op
  | .instr (.avx ..) => "?"

/-! ## The adapter -/

/-- The conditions on a state that hold for every stratum: direction flag clear, every page once and inside the
address space. -/
def stateOk (s : State) : Bool :=
  !s.df && s.mem.all (·.number < 0x10000000000000) && (s.mem.map (·.number)).eraseDups.length == s.mem.length

/-- One case, with the memory made ready before (`load s.mem`), for a caller that runs many cases on one memory. -/
def run (full : Bool) (l : Loaded) (bytes : List UInt8) (s : State) : Reply :=
  match decode ((bytes.take 15).map UInt8.toNat) with
  | none => ⟨none, 0, .notCompared .undecodable ""⟩
  | some (d, n) => ⟨some (text d), n,
    if !stateOk s then .notCompared .outsideRules "direction flag set, or a page twice or out of range"
    else match d with
    | .syscall => .notCompared .syscall "Doppio uses its own contract here, not Kraken"
    | _ =>
      if !covered d then .notCompared .tooWide "Kraken leaves a whole register open"
      else
        let pc := s.rip.toInt64
        gather full l (leaves [] (effects d (start s l) pc (pc + Int64.ofNat n)))⟩

end KrakenSide

/-- Kraken as a `Model`. Every mapped byte is read back in every end state. -/
def kraken : Model := fun bytes s => KrakenSide.run true (KrakenSide.load s.mem) bytes s

/-- The same with the shortcut for memory that RULES.md section 2 admits. `KrakenSideTest.lean` compares the two. -/
def krakenFast : Model := fun bytes s => KrakenSide.run false (KrakenSide.load s.mem) bytes s

end XCheck
