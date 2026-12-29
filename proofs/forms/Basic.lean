import Regs

/-!
# The shared parts of every form's proof

Operands, the last step of a proof (`finish`), and the flags of a whole instruction.
-/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags)

/-! ## Operands -/

/-- An immediate at the width of the operation. -/
def immOf (w : Width) (i : Int64) : Bits (sizeOf w).bits := i.toBitVec.setWidth _

def srcOf {w : Width} : Kraken.X64.Operand w → Option (X86.Insn.RegMemImm (sizeOf w))
  | .regOrMem (.reg x) => some (.reg (regOf x))
  | .imm (.int64 i) => some (.imm (immOf w i))
  | _ => none

def riOf {w : Width} : Kraken.X64.Operand w → Option (X86.Insn.RegImm (sizeOf w))
  | .regOrMem (.reg x) => some (.reg (regOf x))
  | .imm (.int64 i) => some (.imm (immOf w i))
  | _ => none

section
variable {p : X86.Profile} {e : Sem.Env} {k : Reg64s} {r : Regs}

theorem wp_readReg (h : GprRel k r.gpr) {w : Width} (x : Kraken.X64.Reg w)
    {Q : REnd (Bits (sizeOf w).bits × Regs) → Prop} :
    Wp p e (X86.Insn.readReg (regOf x)) r Q ↔ Q (.ret (up (k.get x), r)) := by
  unfold Wp; rw [readReg_eq h]; rfl

theorem wp_writeReg (h : GprRel k r.gpr) {w : Width} (x : Kraken.X64.Reg w) (v : w.type) {Q : REnd (Unit × Regs) → Prop}
    (hQ : ∀ g, GprRel (k.set x v) g → HighKept r.gpr g → Q (.ret ((), { r with gpr := g }))) :
    Wp p e (X86.Insn.writeReg (regOf x) (up v)) r Q := by
  obtain ⟨g, h1, h2, h3⟩ := writeReg_eq h x v e
  unfold Wp; rw [h1]; exact hQ g h2 h3

/-- A source operand that is a register or an immediate has one value, which both models read. -/
theorem src_value [Kraken.Labels] [Kraken.X64.AddressSize] {s : MachineData} (h : GprRel s.regs r.gpr) {w : Width}
    {o : Kraken.X64.Operand w} {x : X86.Insn.RegMemImm (sizeOf w)} (ho : srcOf o = some x) (q : Std.Rco Int64) :
    ∃ v : w.type, x.read e r = .ret (up v, r) ∧ ∀ ret, o.interp s q ret = ret v s := by
  match o, ho with
  | .regOrMem (.reg y), ho => cases ho; exact ⟨_, readReg_eq h y e, fun _ => rfl⟩
  | .imm (.int64 i), ho => cases ho; exact ⟨i.toBitVec.setWidth _, by cases w <;> rfl, fun _ => rfl⟩

theorem ri_value [Kraken.Labels] [Kraken.X64.AddressSize] {s : MachineData} (h : GprRel s.regs r.gpr) {w : Width}
    {o : Kraken.X64.Operand w} {x : X86.Insn.RegImm (sizeOf w)} (ho : riOf o = some x) (q : Std.Rco Int64) :
    ∃ v : w.type, x.read e r = .ret (up v, r) ∧ ∀ ret, o.interp s q ret = ret v s := by
  match o, ho with
  | .regOrMem (.reg y), ho => cases ho; exact ⟨_, readReg_eq h y e, fun _ => rfl⟩
  | .imm (.int64 i), ho => cases ho; exact ⟨i.toBitVec.setWidth _, by cases w <;> rfl, fun _ => rfl⟩

theorem wp_ret {α : Type} {m : Sem α} {a : α} {r' : Regs} (h : m e r = .ret (a, r')) {Q : REnd (α × Regs) → Prop} :
    Wp p e m r Q ↔ Q (.ret (a, r')) := by
  unfold Wp; rw [h]; rfl

end

/-! ## Flags -/

structure FlagsRel (k : StatusFlags) (f : X86.Flags) : Prop where
  cf : k.cf = f.cf
  pf : k.pf = f.pf
  af : k.af = f.af
  zf : k.zf = f.zf
  sf : k.sf = f.sf
  of : k.of = f.of

theorem Related.flags {m : Kraken.X64.MachineState} {r : Regs} (h : Related m r) : FlagsRel m.data.status r.flags :=
  ⟨h.cf, h.pf, h.af, h.zf, h.sf, h.of⟩

theorem next_rip (pc : Int64) (len : Nat) : (pc + Int64.ofNat len).toBitVec = pc.toBitVec + BitVec.ofNat 64 len := rfl

/-- The last step: the state after an instruction that changed registers and flags at most, and did not jump. -/
theorem finish {s : MachineData} {pc : Int64} {r : Regs} (rel : Related ⟨s, pc⟩ r) (len : Nat) {k : Reg64s}
    {st : StatusFlags} {g : X86.Table X86.Gpr (Bits 64)} {f : X86.Flags} (hg : GprRel k g) (hh : HighKept r.gpr g)
    (hf : FlagsRel st f) (hd : f.df = r.flags.df) :
    SameEnd s r (.ret { r with rip := r.rip + BitVec.ofNat 64 len, gpr := g, flags := f })
      (.next ⟨{ s with regs := k, status := st }, pc + Int64.ofNat len⟩) :=
  ⟨⟨hg, by rw [next_rip, rel.rip], hf.cf, hf.pf, hf.af, hf.zf, hf.sf, hf.of, rel.df.trans hd.symm⟩, ⟨rfl, hh⟩, rfl, rfl⟩

theorem zf_eq {n : Nat} (x : BitVec n) : (x == 0#n) = (x == BitVec.zero n) := rfl

section
variable {n : Nat} (w : Wide n) (a b x : BitVec n) (c : Bool) (f : X86.Flags)

/-- ZF, SF and PF of a result. -/
theorem result_flags {cf af of : Bool} {g : X86.Flags} (hc : cf = g.cf) (ha : af = g.af) (ho : of = g.of)
    (hz : (X86.Insn.resultFlags x f).zf = g.zf) (hs : (X86.Insn.resultFlags x f).sf = g.sf)
    (hp : (X86.Insn.resultFlags x f).pf = g.pf) :
    FlagsRel (StatusFlags.from_result x ⟨cf, af, of⟩) g :=
  ⟨hc, (parity x).symm.trans hp, ha, hz, (msb_eq x).symm.trans hs, ho⟩

include w

/-- Kraken adds in the order source, destination. -/
theorem add_flags (h : x = a + b + BitVec.ofNat n c.toNat) :
    FlagsRel (StatusFlags.from_result x
      ⟨x.unsigned != b.unsigned + a.unsigned + (c.toNat : Int),
       (x.take 4).unsigned != (b.take 4).unsigned + (a.take 4).unsigned + (c.toNat : Int),
       x.signed != b.signed + a.signed + (c.toNat : Int)⟩) (X86.Insn.addFlags a b x f) := by
  refine result_flags x f ?_ ?_ ?_ rfl rfl rfl
  · rw [Int.add_comm b.unsigned]; exact (sum_cf w a b x c h).symm
  · rw [Int.add_comm (b.take 4).unsigned]; exact (sum_af w a b x c h).symm
  · rw [Int.add_comm b.signed]; exact (sum_of w a b x c h).symm

theorem sub_flags (h : x = a - b - BitVec.ofNat n c.toNat) :
    FlagsRel (StatusFlags.from_result x
      ⟨x.unsigned != a.unsigned - b.unsigned - (c.toNat : Int),
       (x.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned - (c.toNat : Int),
       x.signed != a.signed - b.signed - (c.toNat : Int)⟩) (X86.Insn.subFlags a b x f) :=
  result_flags x f (dif_cf w a b x c h).symm (dif_af w a b x c h).symm (dif_of w a b x c h).symm rfl rfl rfl

end

/-! ## The frame of every proof -/

/-- The registers after the fetch of `len` bytes. -/
def fetched (r : Regs) (len : Nat) : Regs := { r with rip := r.rip + BitVec.ofNat 64 len }

/-- What is left to show after both instructions are opened: Rattle's family `m` from the registers after the fetch,
against Kraken's operation `op`. -/
def Goal (p : X86.Profile) (c : X86.CpuModel) {w : Width} (op : Kraken.X64.Operation w) (m : Sem Unit) (len : Nat)
    (s : MachineData) (pc : Int64) (r : Regs) : Prop :=
  Wp p ⟨c, r⟩ m (fetched r len) fun o =>
    ∃ o', KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w op ⟨pc, pc + Int64.ofNat len⟩ s
        (fun data => .done ⟨data, pc + Int64.ofNat len⟩) (fun target data => .done ⟨data, target⟩)) o' ∧
      SameEnd s r (match o with | .ret x => .ret x.2 | .exit x => .exit x) o'

/-- For the families of general instructions, `dispatch` checks nothing. -/
theorem covers_op {p : X86.Profile} {c : X86.CpuModel} {w : Width} {op : Kraken.X64.Operation w} {i : X86.Instr}
    {m : Sem Unit} {len : Nat} (hi : i.dispatch = m)
    (h : ∀ (s : MachineData) (pc : Int64) (r : Regs), Related ⟨s, pc⟩ r → Mode r → Inside p i len r →
      Goal p c op m len s pc r) :
    Covers p c (.instr (.regular .W64 w op)) i len :=
  covers_of_wp fun s pc r rel mode inside => hi ▸ h s pc r rel mode inside

theorem run_move (i : X86.Insn.Move) : (X86.Instr.move i).dispatch = i.run := rfl
theorem run_arith (i : X86.Insn.Arithmetic) : (X86.Instr.arithmetic i).dispatch = i.run := rfl
theorem run_shift (i : X86.Insn.Shift) : (X86.Instr.shift i).dispatch = i.run := rfl
theorem run_bitOps (i : X86.Insn.BitOps) : (X86.Instr.bitOps i).dispatch = i.run := rfl
theorem run_branch (i : X86.Insn.Branch) : (X86.Instr.branch i).dispatch = i.run := rfl
theorem run_exchange (i : X86.Insn.Exchange) : (X86.Instr.exchange i).dispatch = i.run := rfl
theorem run_cache (i : X86.Insn.CacheInstr) : (X86.Instr.cache i).dispatch = i.run := rfl

/-- The registers after the fetch are the start registers but for `rip`, so a normal end needs only this. -/
theorem goal_end {w : Width} {op : Kraken.X64.Operation w}
    {len : Nat} {s : MachineData} {pc : Int64} {r : Regs} (rel : Related ⟨s, pc⟩ r) {k : Reg64s}
    {st : StatusFlags} {g : X86.Table X86.Gpr (Bits 64)} {f : X86.Flags} (hg : GprRel k g) (hh : HighKept r.gpr g)
    (hf : FlagsRel st f) (hd : f.df = r.flags.df)
    (hk : KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w op ⟨pc, pc + Int64.ofNat len⟩ s
        (fun data => .done ⟨data, pc + Int64.ofNat len⟩) (fun target data => .done ⟨data, target⟩))
      (.next ⟨{ s with regs := k, status := st }, pc + Int64.ofNat len⟩)) :
    ∃ o', KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w op ⟨pc, pc + Int64.ofNat len⟩ s
        (fun data => .done ⟨data, pc + Int64.ofNat len⟩) (fun target data => .done ⟨data, target⟩)) o' ∧
      SameEnd s r (.ret { fetched r len with gpr := g, flags := f }) o' :=
  ⟨_, hk, finish rel len hg hh hf hd⟩

/-- An update in place of a register, which returns the old value. -/
theorem wp_modify {p : X86.Profile} {e : Sem.Env} {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) {w : Width}
    (d : Kraken.X64.Reg w) (f : Bits (sizeOf w).bits → Bits (sizeOf w).bits) (v : w.type) (hv : f (up (k.get d)) = up v)
    {Q : REnd (Bits (sizeOf w).bits × Regs) → Prop}
    (hQ : ∀ g, GprRel (k.set d v) g → HighKept r.gpr g → Q (.ret (up (k.get d), { r with gpr := g }))) :
    Wp p e (X86.Insn.Ndd.modify (.inPlace (.reg (regOf d))) f) r Q := by
  change Wp p e (do let old ← X86.Insn.readReg (regOf d); X86.Insn.writeReg (regOf d) (f old); pure old) r _
  rw [wp_bind, wp_readReg h, next_ret, wp_bind, hv]
  refine wp_writeReg h d _ fun g hg hh => ?_
  rw [next_ret, wp_pure]
  exact hQ g hg hh

/-- The same with the flags after it. -/
theorem wp_modifyWithFlags {p : X86.Profile} {e : Sem.Env} {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) {w : Width}
    (d : Kraken.X64.Reg w) (f : Bits (sizeOf w).bits → Bits (sizeOf w).bits)
    (flags : (old new : Bits (sizeOf w).bits) → Sem Unit) (v : w.type) (hv : f (up (k.get d)) = up v)
    {Q : REnd (Unit × Regs) → Prop}
    (hQ : ∀ g, GprRel (k.set d v) g → HighKept r.gpr g → Wp p e (flags (up (k.get d)) (up v)) { r with gpr := g } Q) :
    Wp p e (X86.Insn.Ndd.modifyWithFlags (.inPlace (.reg (regOf d))) f flags) r Q := by
  unfold X86.Insn.Ndd.modifyWithFlags
  rw [wp_bind]
  refine (wp_ret (a := ()) (r' := r) rfl).2 ?_
  rw [next_ret, wp_bind]
  refine wp_modify h d f v hv fun g hg hh => ?_
  rw [next_ret, hv]
  exact hQ g hg hh

/-- Flags of which some are left undefined. -/
theorem wp_leaving {p : X86.Profile} {e : Sem.Env} {r : Regs} (set : X86.Flags → X86.Flags) (l : List X86.Flag)
    (u : X86.ChipResult) {n : Nat} (operands : List (Bits n)) {Q : REnd (Unit × Regs) → Prop}
    (hQ : ∀ f, Agree l (set r.flags) f → Q (.ret ((), { r with flags := f }))) :
    Wp p e (X86.Insn.FlagChange.write (.leaving set l u operands)) r Q := by
  unfold X86.Insn.FlagChange.write
  dsimp only
  rw [wp_bind]
  refine (wp_ret (a := ()) (r' := { r with flags := set r.flags }) rfl).2 ?_
  rw [next_ret]
  exact wp_undefine u operands l _ hQ

/-! ## Sizes from 16 bits up -/

def wOf : X86.Size16Up → Width
  | .b16 => .W16 | .b32 => .W32 | .b64 => .W64

theorem wOf_bits (z : X86.Size16Up) : (wOf z).bits = z.size.bits := by cases z <;> rfl

abbrev upz {z : X86.Size16Up} (v : (wOf z).type) : Bits z.size.bits := BitVec.cast (wOf_bits z) v

theorem wp_readGpr {p : X86.Profile} {e : Sem.Env} {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) (z : X86.Size16Up)
    (a : Reg64) {Q : REnd (Bits z.size.bits × Regs) → Prop} :
    Wp p e (X86.Insn.readGpr z.size (gprOf a)) r Q ↔ Q (.ret (upz (k.get (.low a (wOf z))), r)) := by
  cases z
  · exact wp_readReg h (.low a .W16)
  · exact wp_readReg h (.low a .W32)
  · exact wp_readReg h (.low a .W64)

theorem wp_writeGpr {p : X86.Profile} {e : Sem.Env} {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) (z : X86.Size16Up)
    (a : Reg64) (v : (wOf z).type) {Q : REnd (Unit × Regs) → Prop}
    (hQ : ∀ g, GprRel (k.set (.low a (wOf z)) v) g → HighKept r.gpr g → Q (.ret ((), { r with gpr := g }))) :
    Wp p e (X86.Insn.writeGpr z.size (gprOf a) (upz v)) r Q := by
  cases z
  · exact wp_writeReg h (.low a .W16) v hQ
  · exact wp_writeReg h (.low a .W32) v hQ
  · exact wp_writeReg h (.low a .W64) v hQ

/-- A source operand of these sizes that is a register or an immediate. -/
def srczOf {z : X86.Size16Up} (b : Reg64) : X86.Insn.RegMem z.size := .reg (.low (gprOf b))

theorem wp_quirk {p : X86.Profile} {e : Sem.Env} {r : Regs} (q : X86.Quirk) {Q : REnd (Bool × Regs) → Prop}
    (h : ∀ b, Q (.ret (b, r))) : Wp p e (Sem.quirk q) r Q := by
  unfold Sem.quirk
  rw [wp_bind, wp_cpu, next_ret]
  dsimp only
  split
  · unfold Sem.usually
    rw [wp_bind]
    refine wp_shows _ fun b _ => ?_
    exact h _
  · exact h _

end XForms
