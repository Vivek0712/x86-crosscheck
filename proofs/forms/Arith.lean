import Basic

/-! # ADD, SUB, CMP, INC, DEC, NEG, NOT, ADC, SBB, AND, OR, XOR, TEST on registers and immediates -/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open X86.Insn
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags)

/-! ## Flags, stated for the widths of both models -/

section
variable {w : Width} (a b v : w.type) (f : X86.Flags)

theorem flags_adc (c : Bool) (h : v = a + b + BitVec.ofNat _ c.toNat) :
    FlagsRel (StatusFlags.from_result v
      ⟨v.unsigned != b.unsigned + a.unsigned + (c.toNat : Int),
       (v.take 4).unsigned != (b.take 4).unsigned + (a.take 4).unsigned + (c.toNat : Int),
       v.signed != b.signed + a.signed + (c.toNat : Int)⟩) (addFlags (up a) (up b) (up v) f) := by
  have := add_flags (wide w) a b v c f h
  cases w <;> exact this

theorem flags_sbb (c : Bool) (h : v = a - b - BitVec.ofNat _ c.toNat) :
    FlagsRel (StatusFlags.from_result v
      ⟨v.unsigned != a.unsigned - b.unsigned - (c.toNat : Int),
       (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned - (c.toNat : Int),
       v.signed != a.signed - b.signed - (c.toNat : Int)⟩) (subFlags (up a) (up b) (up v) f) := by
  have := sub_flags (wide w) a b v c f h
  cases w <;> exact this

theorem flags_add (h : v = a + b) :
    FlagsRel (StatusFlags.from_result v
      ⟨v.unsigned != b.unsigned + a.unsigned, (v.take 4).unsigned != (b.take 4).unsigned + (a.take 4).unsigned,
       v.signed != b.signed + a.signed⟩) (addFlags (up a) (up b) (up v) f) := by
  have := flags_adc a b v f false (by rw [h]; exact (BitVec.add_zero _).symm)
  simpa only [Bool.toNat_false, Int.ofNat_zero, Int.natCast_zero, Int.add_zero] using this

theorem flags_sub (h : v = a - b) :
    FlagsRel (StatusFlags.from_result v
      ⟨v.unsigned != a.unsigned - b.unsigned, (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned,
       v.signed != a.signed - b.signed⟩) (subFlags (up a) (up b) (up v) f) := by
  have := flags_sbb a b v f false (by rw [h]; exact (BitVec.sub_zero _).symm)
  simpa only [Bool.toNat_false, Int.ofNat_zero, Int.natCast_zero, Int.sub_zero] using this

theorem FlagsRel.keepCarry {x af of cf : Bool} {n : Nat} {y : BitVec n} {g : X86.Flags} (hc : cf = f.cf)
    (h : FlagsRel (StatusFlags.from_result y ⟨x, af, of⟩) g) :
    FlagsRel (StatusFlags.from_result y ⟨cf, af, of⟩) { g with cf := f.cf } :=
  ⟨hc, h.pf, h.af, h.zf, h.sf, h.of⟩

theorem one_unsigned {w : Width} : (1 : w.type).unsigned = 1 := by cases w <;> rfl
theorem one_low {w : Width} : ((1 : w.type).take 4).unsigned = 1 := by cases w <;> rfl
theorem one_signed {w : Width} : (1 : w.type).signed = 1 := by cases w <;> rfl

theorem flags_inc {cf : Bool} (hc : cf = f.cf) (h : v = a + 1) :
    FlagsRel (StatusFlags.from_result v
      ⟨cf, (v.take 4).unsigned != (a.take 4).unsigned + 1, v.signed != a.signed + 1⟩)
      (UnaryOp.flags (up a) (up v) f .inc) := by
  have := flags_add a 1 v f h
  rw [one_unsigned, one_low, one_signed, Int.add_comm 1 (BitVec.signed a), Int.add_comm 1 (BitVec.unsigned (a.take 4))] at this
  have := this.keepCarry f hc
  cases w <;> exact this

theorem flags_dec {cf : Bool} (hc : cf = f.cf) (h : v = a - 1) :
    FlagsRel (StatusFlags.from_result v
      ⟨cf, (v.take 4).unsigned != (a.take 4).unsigned - 1, v.signed != a.signed - 1⟩)
      (UnaryOp.flags (up a) (up v) f .dec) := by
  have := flags_sub a 1 v f h
  rw [one_unsigned, one_low, one_signed] at this
  have := this.keepCarry f hc
  cases w <;> exact this

theorem flags_neg (h : v = -a) :
    FlagsRel (StatusFlags.from_result v ⟨a != 0, a.take 4 != 0, v.signed != -a.signed⟩)
      (UnaryOp.flags (up a) (up v) f .neg) := by
  have h' : v = 0 - a := by rw [h]; exact (BitVec.zero_sub a).symm
  have := flags_sub 0 a v f h'
  have hn := dif_nat (wide w) 0 a v false (by rw [h']; exact (BitVec.sub_zero _).symm)
  have e1 : (a != 0) = (v.unsigned != (0 : w.type).unsigned - a.unsigned) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.unsigned]
    cases w <;> simp at * <;> omega
  have e2 : (a.take 4 != 0) = ((v.take 4).unsigned != ((0 : w.type).take 4).unsigned - (a.take 4).unsigned) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.unsigned, BitVec.take, BitVec.extractLsb'_toNat]
    cases w <;> simp at * <;> omega
  have e3 : (v.signed != -a.signed) = (v.signed != (0 : w.type).signed - a.signed) := by
    have : (0 : w.type).signed = 0 := by cases w <;> rfl
    rw [this, Int.zero_sub]
  rw [e1, e2, e3]
  cases w <;> exact this

/-- AND, OR, XOR and TEST: AF is free in both models. -/
theorem flags_logic {g : X86.Flags} (h : Agree [.af] ((fun f => { resultFlags (up v) f with cf := false, of := false }) f) g) :
    FlagsRel (StatusFlags.from_result v ⟨false, g.af, false⟩) g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp at h1 h2 h4 h5 h6
  refine ⟨h1.symm, ?_, rfl, ?_, ?_, h6.symm⟩
  · rw [h2]; cases w <;> exact (parity v).symm
  · rw [h4]; cases w <;> rfl
  · rw [h5]; cases w <;> exact (msb_eq v).symm

end

/-! ## The operations -/

/-- Open the operation on Kraken's side, where the source operand has the value given by `h`. -/
macro "kraken_end" h:term : tactic => `(tactic| (
  simp only [Kraken.X64.Operation.interp]
  first
    | (rw [($h : _)]; exact rfl)
    | (rw [($h : _)]; exact ⟨_, rfl⟩)
    | exact rfl))

section
variable (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {w : Width}

theorem cover_add (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)} (ho : srcOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.add (.reg d) o)))
      (.arithmetic (.alu .add (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  unfold Goal Arithmetic.run
  rw [wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret]
  refine wp_modifyWithFlags (k := s.regs) hg d _ _ (b + s.regs.get d) ?_ fun g hg' hh => ?_
  · cases w <;> exact BitVec.add_comm _ _
  refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
  refine goal_end (f := addFlags _ _ _ _) rel hg' hh ?_ rfl (by kraken_end (h2 _))
  exact flags_add _ b _ _ (BitVec.add_comm _ _)

theorem cover_sub (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)} (ho : srcOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.sub (.reg d) o)))
      (.arithmetic (.alu .sub (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  unfold Goal Arithmetic.run
  rw [wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret]
  refine wp_modifyWithFlags (k := s.regs) hg d _ _ (s.regs.get d - b) ?_ fun g hg' hh => ?_
  · cases w <;> rfl
  refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
  refine goal_end (f := subFlags _ _ _ _) rel hg' hh ?_ rfl (by kraken_end (h2 _))
  exact flags_sub _ b _ _ rfl

theorem cover_adc (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)} (ho : srcOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.adc (.reg d) o)))
      (.arithmetic (.withCarry .adc (sizeOf w) (.inPlace (.reg (regOf d) x)))) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  have hc : s.status.cf = r.flags.cf := rel.cf
  have hv : (CarryOp.adc.apply r.flags.cf (up (s.regs.get d)) (up b) : Bits (sizeOf w).bits) =
      up (b + s.regs.get d + BitVec.ofNat _ s.status.cf.toNat) := by
    rw [hc, BitVec.add_comm b]
    cases w <;> cases r.flags.cf <;> rfl
  unfold Goal Arithmetic.run
  rw [wp_bind, wp_regs, next_ret, wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret, wp_bind]
  refine wp_modify (k := s.regs) hg d _ _ hv fun g hg' hh => ?_
  rw [next_ret]
  refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
  refine goal_end (f := addFlags _ _ _ _) rel hg' hh ?_ rfl (by kraken_end (h2 _))
  have := flags_adc (s.regs.get d) b _ (fetched r len).flags s.status.cf (congrArg (· + _) (BitVec.add_comm b _))
  rw [← hv] at this
  exact this

theorem cover_sbb (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)} (ho : srcOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.sbb (.reg d) o)))
      (.arithmetic (.withCarry .sbb (sizeOf w) (.inPlace (.reg (regOf d) x)))) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  have hc : s.status.cf = r.flags.cf := rel.cf
  have hv : (CarryOp.sbb.apply r.flags.cf (up (s.regs.get d)) (up b) : Bits (sizeOf w).bits) =
      up (s.regs.get d - b - BitVec.ofNat _ s.status.cf.toNat) := by
    rw [hc]
    cases w <;> cases r.flags.cf <;> rfl
  unfold Goal Arithmetic.run
  rw [wp_bind, wp_regs, next_ret, wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret, wp_bind]
  refine wp_modify (k := s.regs) hg d _ _ hv fun g hg' hh => ?_
  rw [next_ret]
  refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
  refine goal_end (f := subFlags _ _ _ _) rel hg' hh ?_ rfl (by kraken_end (h2 _))
  have := flags_sbb (s.regs.get d) b _ (fetched r len).flags s.status.cf rfl
  rw [← hv] at this
  exact this

theorem cover_cmp (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)} (ho : srcOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.cmp (.reg d) o)))
      (.arithmetic (.cmp (sizeOf w) (.reg (regOf d) x))) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  unfold Goal Arithmetic.run comparePair
  dsimp only [TwoOperands.left, TwoOperands.readRight, RegMem.read]
  rw [wp_bind, wp_readReg (k := s.regs) hg, next_ret, wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret]
  refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
  refine goal_end (g := r.gpr) (f := subFlags _ _ _ _) rel rel.regs (.refl _) ?_ rfl
    (by simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]; rw [h2]; exact rfl)
  have := flags_sub (s.regs.get d) b _ (fetched r len).flags rfl
  cases w <;> exact this

theorem cover_unary {op : UnaryOp} (d : Kraken.X64.Reg w) {kop : Kraken.X64.Operation w}
    (hop : (op = .inc ∧ kop = .inc (.reg d)) ∨ (op = .dec ∧ kop = .dec (.reg d)) ∨ (op = .neg ∧ kop = .neg (.reg d))) :
    Covers p c (.instr (.regular .W64 w kop))
      (.arithmetic (.unary op (sizeOf w) (.inPlace (.reg (regOf d))) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Arithmetic.run
  dsimp only
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine wp_modifyWithFlags (k := s.regs) hg d _ _ (s.regs.get d + 1) (by cases w <;> rfl) fun g hg' hh => ?_
    refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
    refine goal_end (f := UnaryOp.flags _ _ _ .inc) rel hg' hh ?_ rfl
      (by simp only [Kraken.X64.Operation.interp]; exact rfl)
    exact flags_inc (s.regs.get d) _ _ rel.cf rfl
  · refine wp_modifyWithFlags (k := s.regs) hg d _ _ (s.regs.get d - 1) (by cases w <;> rfl) fun g hg' hh => ?_
    refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
    refine goal_end (f := UnaryOp.flags _ _ _ .dec) rel hg' hh ?_ rfl
      (by simp only [Kraken.X64.Operation.interp]; exact rfl)
    exact flags_dec (s.regs.get d) _ _ rel.cf rfl
  · refine wp_modifyWithFlags (k := s.regs) hg d _ _ (-s.regs.get d) (by cases w <;> rfl) fun g hg' hh => ?_
    refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
    refine goal_end (f := UnaryOp.flags _ _ _ .neg) rel hg' hh ?_ rfl
      (by simp only [Kraken.X64.Operation.interp]; exact rfl)
    exact flags_neg (s.regs.get d) _ _ rfl

theorem cover_not (d : Kraken.X64.Reg w) :
    Covers p c (.instr (.regular .W64 w (.not (.reg d))))
      (.arithmetic (.not (sizeOf w) (.inPlace (.reg (regOf d))))) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Arithmetic.run Sem.void
  dsimp only
  rw [wp_bind]
  refine wp_modify (k := s.regs) hg d _ (~~~s.regs.get d) (by cases w <;> rfl) fun g hg' hh => ?_
  rw [next_ret, wp_pure]
  exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)

theorem cover_logic {op : AluOp} (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegMemImm (sizeOf w)}
    (ho : srcOf o = some x) {kop : Kraken.X64.Operation w}
    (hop : (op = .and ∧ kop = .and (.reg d) o) ∨ (op = .or ∧ kop = .or (.reg d) o) ∨ (op = .xor ∧ kop = .xor (.reg d) o)) :
    Covers p c (.instr (.regular .W64 w kop))
      (.arithmetic (.alu op (sizeOf w) (.inPlace (.reg (regOf d) x)) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := src_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  unfold Goal Arithmetic.run
  rw [wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine wp_modifyWithFlags (k := s.regs) hg d _ _ (s.regs.get d &&& b) (by cases w <;> rfl) fun g hg' hh => ?_
    refine wp_leaving _ _ _ _ fun f hf => ?_
    refine goal_end rel hg' hh (flags_logic _ _ hf) hf.df ?_
    simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]; rw [h2]; exact ⟨_, rfl⟩
  · refine wp_modifyWithFlags (k := s.regs) hg d _ _ (s.regs.get d ||| b) (by cases w <;> rfl) fun g hg' hh => ?_
    refine wp_leaving _ _ _ _ fun f hf => ?_
    refine goal_end rel hg' hh (flags_logic _ _ hf) hf.df ?_
    simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]; rw [h2]; exact ⟨_, rfl⟩
  · refine wp_modifyWithFlags (k := s.regs) hg d _ _ (s.regs.get d ^^^ b) (by cases w <;> rfl) fun g hg' hh => ?_
    refine wp_leaving _ _ _ _ fun f hf => ?_
    refine goal_end rel hg' hh (flags_logic _ _ hf) hf.df ?_
    simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]; rw [h2]; exact ⟨_, rfl⟩

theorem cover_test (d : Kraken.X64.Reg w) {o : Kraken.X64.Operand w} {x : RegImm (sizeOf w)} (ho : riOf o = some x) :
    Covers p c (.instr (.regular .W64 w (.test (.reg d) o)))
      (.arithmetic (.test (sizeOf w) (.reg (regOf d)) x)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  letI := noLabels
  letI : Kraken.X64.AddressSize := ⟨.W64⟩
  obtain ⟨b, h1, h2⟩ := ri_value (e := ⟨c, r⟩) (r := fetched r len) (s := s) hg ho ⟨pc, pc + Int64.ofNat len⟩
  unfold Goal Arithmetic.run testPair
  dsimp only [RegMem.read]
  rw [wp_bind, wp_readReg (k := s.regs) hg, next_ret, wp_bind]
  refine (wp_ret h1).2 ?_
  rw [next_ret]
  have hv : (up (s.regs.get d) &&& up b : Bits (sizeOf w).bits) = up (s.regs.get d &&& b) := by cases w <;> rfl
  rw [hv]
  refine wp_leaving _ _ _ _ fun f hf => ?_
  refine goal_end (g := r.gpr) rel rel.regs (.refl _) (flags_logic _ _ hf) hf.df ?_
  simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]; rw [h2]; exact ⟨_, rfl⟩

end
end XForms
