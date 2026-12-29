import X86.Model
import X86.Chip.Standing
import Kraken.X64.OmniSemantics
import DoppioDecode

/-!
# What "Kraken covers Rattle" means

This file holds definitions, and three small theorems that tie them to the models. Read it to judge the
theorems in `Main.lean`. Nothing here depends on the test harness: both sides are taken from the models.

* `KAllows e o`: the Kraken effect tree `e` may end in `o`. `kall_iff` shows that Doppio's use of Kraken,
  `Effects.All post`, holds exactly if every end that `KAllows` lists is a normal end with `post`.
* `RAllows p t o`: the Rattle request tree `t` may end in `o` on a machine with the profile `p`. A choice may
  be answered in every way that `p` admits, and every other request in every way that its type allows.
* `Covers`: from every pair of related states, Rattle has at least one end, and for each of its ends Kraken
  allows an end that is the same in all 16 registers, `rip`, all six status flags and DF, with the rest of
  both states unchanged.
-/

namespace XForms

open Kraken.X64 (MachineData MachineState)
open Doppio.Bytes (Decoded)

/-! ## The ends that Kraken allows -/

inductive KEnd where
  | next (m : MachineState)
  | divide
  /-- Any other end of the tree: unmapped memory, misaligned stack, or no meaning. -/
  | other

def KAllows : Kraken.X64.Effects → KEnd → Prop
  | .done m, o => o = .next m
  | .divide_error, o => o = .divide
  | @Kraken.Effects.undefined _ _ _ cont, o => ∃ v, KAllows (cont v) o
  | .require_read_access _ ok, o | .require_write_access _ ok, o | .require_exec_access _ ok, o => KAllows (ok ()) o
  | .unimplemented _, o | .gp_unaligned _ _, o | .unaligned_sp _, o | .nonmem_load _ _ _ _, o
  | .nonmem_store _ _ _ _, o | .nonmem_rmw _ _ _ _ _, o => o = .other

/-- `Effects.All`, on which Doppio's theorem rests, speaks of exactly the ends in `KAllows`. -/
theorem kall_iff (post : MachineState → Prop) (e : Kraken.X64.Effects) :
    e.All post ↔ ∀ o, KAllows e o → ∃ m, o = .next m ∧ post m := by
  induction e with
  | undefined cont ih =>
    simp only [Kraken.Effects.All, KAllows, ih]
    exact ⟨fun h o ⟨v, hv⟩ => h v o hv, fun h v o hv => h o ⟨v, hv⟩⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih => exact ih ()
  | _ => simp [Kraken.Effects.All, KAllows]

/-- No labels, as in `step` of `Doppio/Headline/Process.lean`. -/
@[reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

/-- What `step` of `Doppio/Headline/Process.lean` does with a decoded instruction at `pc`, of which `next` is the
address after it. System calls have no meaning in Kraken. -/
def kraken (d : Decoded) (s : MachineData) (pc next : Int64) : Kraken.X64.Effects :=
  letI := noLabels
  match d with
  | .syscall => .unimplemented "syscall"
  | .jcc cc distance => .done ⟨s, if cc.interp s.status then next + distance else next⟩
  | .instr i => i.interp s ⟨pc, next⟩ (fun data => .done ⟨data, next⟩) (fun target data => .done ⟨data, target⟩)

/-! ## The ends that Rattle allows -/

inductive REnd (α : Type) where
  | ret (a : α)
  | exit (x : X86.Exit)

/-- The answers that a request may get. Memory and the platform may answer anything: no form proved here asks. -/
def Admits (p : X86.Profile) : (q : X86.Req) → q.Ans → Prop
  | .choice d, shown => (p d).admits shown = true
  | .any bound, k => k ≤ bound
  | _, _ => True

inductive RAllows (p : X86.Profile) {α : Type} : X86.Prog α → REnd α → Prop
  | ret (a : α) : RAllows p (.ret a) (.ret a)
  | exit (x : X86.Exit) : RAllows p (.exit x) (.exit x)
  | ask {q : X86.Req} {k : q.Ans → X86.Prog α} (a : q.Ans) (h : Admits p q a) {o : REnd α}
      (rest : RAllows p (k a) o) : RAllows p (.ask q k) o

/-- One instruction of `len` bytes from the registers `r`, whose `rip` is at the instruction. Rattle's own cycle
moves `rip` on before it runs the instruction, and a fault goes back to `r`. -/
def rattle (c : X86.CpuModel) (i : X86.Instr) (len : Nat) (r : X86.Regs) : X86.Prog X86.Regs :=
  (i.run ⟨c, r⟩ { r with rip := r.rip + BitVec.ofNat 64 len }).bind fun x => .ret x.2

/-! ## Related states -/

def gprOf : Kraken.X64.Reg64 → X86.Gpr
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx | .rsi => .rsi | .rdi => .rdi | .rsp => .rsp
  | .rbp => .rbp | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11 | .r12 => .r12 | .r13 => .r13
  | .r14 => .r14 | .r15 => .r15

structure Related (m : MachineState) (r : X86.Regs) : Prop where
  regs : ∀ g, m.data.regs.get64 g = r.gpr.get (gprOf g)
  rip : m.pc.toBitVec = r.rip
  cf : m.data.status.cf = r.flags.cf
  pf : m.data.status.pf = r.flags.pf
  af : m.data.status.af = r.flags.af
  zf : m.data.status.zf = r.flags.zf
  sf : m.data.status.sf = r.flags.sf
  of : m.data.status.of = r.flags.of
  df : m.data.df = r.flags.df

/-- `t` differs from `r` in the 16 registers, `rip` and the flags at most. The rest is the registers r16 to r31,
the system flags, segments, vector, mask, x87 and control registers, and all hidden state. -/
def RattleFrame (r t : X86.Regs) : Prop :=
  t = { r with gpr := t.gpr, rip := t.rip, flags := t.flags } ∧
    ∀ g : X86.Gpr, 16 ≤ g.number → t.gpr.get g = r.gpr.get g

/-- Kraken's memory and vector registers are as before. -/
def KrakenFrame (s t : MachineData) : Prop := t.dmem = s.dmem ∧ t.zmms = s.zmms

/-- Two ends are the same: related normal ends with nothing else changed on either side, or both a divide error. -/
def SameEnd (s : MachineData) (r : X86.Regs) : REnd X86.Regs → KEnd → Prop
  | .ret t, .next m => Related m t ∧ RattleFrame r t ∧ KrakenFrame s m.data
  | .exit (.raise .divideError), .divide => True
  | _, _ => False

/-- 64-bit code, and no indirect branch waits for ENDBR. Both hold of a Linux process without branch tracking. -/
structure Mode (r : X86.Regs) : Prop where
  long : r.in64BitMode = true
  noWait : r.awaitsEndbranch = false

/-! ## The statement -/

/-- The address that a near relative jump of `len` bytes would go to, if the instruction is one that jumps. -/
def jumpTarget (i : X86.Instr) (len : Nat) (r : X86.Regs) : Option (BitVec 64) :=
  match i with
  | .branch (.jmp _ offset) => some (r.rip + BitVec.ofNat 64 len + offset)
  | .branch (.jcc cond _ offset) =>
    if cond.holds r.flags then some (r.rip + BitVec.ofNat 64 len + offset) else none
  | _ => none

/-- The two kinds of states that `Covers` leaves out, because there the models do differ (`Differences.lean`).
Every other instruction and state is inside. -/
structure Inside (p : X86.Profile) (i : X86.Instr) (len : Nat) (r : X86.Regs) : Prop where
  /-- A jump goes to a canonical address. Otherwise Rattle faults at the jump and Kraken goes on. -/
  jump : ∀ a, jumpTarget i len r = some a → X86.Segmentation.canonical r a = true
  /-- 32-bit `bsr` of a zero source: only on processors that never clear the upper half of the destination. -/
  scan : ∀ dst src, i = .bitOps (.scan .high .b32 dst (.reg (.low src))) →
    (p .zeroScanClearsUpperHalf).admits true = true → (r.gpr.get src).setWidth 32 ≠ 0#32

/-- **Kraken covers Rattle** on the instruction that Doppio's decoder reads as `d` and Rattle's as `i`, for the
processor `c`, the profile `p` and every pair of related states. -/
def Covers (p : X86.Profile) (c : X86.CpuModel) (d : Decoded) (i : X86.Instr) (len : Nat) : Prop :=
  ∀ (s : MachineData) (pc : Int64) (r : X86.Regs), Related ⟨s, pc⟩ r → Mode r → Inside p i len r →
    (∃ o, RAllows p (rattle c i len r) o) ∧
    ∀ o, RAllows p (rattle c i len r) o →
      ∃ o', KAllows (kraken d s pc (pc + Int64.ofNat len)) o' ∧ SameEnd s r o o'

/-! ## What the statement gives a user of Kraken -/

/-- If Doppio's proof has shown `post` for a step, then every end that Rattle allows is a normal one (no fault, not
stuck) and is related to a state with `post`. -/
theorem Covers.all {p : X86.Profile} {c : X86.CpuModel} {d : Decoded} {i : X86.Instr} {len : Nat}
    (h : Covers p c d i len) {s : MachineData} {pc : Int64} {r : X86.Regs} (rel : Related ⟨s, pc⟩ r) (mode : Mode r)
    (inside : Inside p i len r) {post : MachineState → Prop}
    (all : (kraken d s pc (pc + Int64.ofNat len)).All post) {o : REnd X86.Regs}
    (ho : RAllows p (rattle c i len r) o) :
    ∃ t m, o = .ret t ∧ post m ∧ Related m t ∧ RattleFrame r t ∧ KrakenFrame s m.data := by
  obtain ⟨o', hk, same⟩ := (h s pc r rel mode inside).2 o ho
  obtain ⟨m, rfl, hp⟩ := (kall_iff post _).1 all o' hk
  match o, same with
  | .ret t, same => exact ⟨t, m, rfl, hp, same⟩
  | .exit x, same => exact absurd same (by unfold SameEnd; split <;> simp_all)

/-- A policy admits "yes" or "no", so a choice always has an answer. -/
theorem admits_some (x : X86.Policy) : ∃ b, x.admits b = true := by
  cases x
  · exact ⟨false, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

end XForms
