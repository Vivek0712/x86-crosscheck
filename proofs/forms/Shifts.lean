import Basic

/-! # SHL, SHR and SAR by a constant or by CL -/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open X86.Insn
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags)

/-! ## The count -/

def countOf : Kraken.X64.ShiftCountExpr → Option ShiftCount
  | .cl => some .cl
  | .imm8 (.int64 i) => some (.imm (i.toBitVec.setWidth 8))
  | _ => none

theorem field_and (x : BitVec 8) (m : Nat) : X86.Bits.field x 0 m = x.toNat &&& (2 ^ m - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [X86.Bits.field, X86.Bits.slice, X86.Bits.zext, X86.Bits.toNat]

/-- Both models mask the count to five bits, or six for a 64-bit operand. -/
theorem masked_eq {s : MachineData} {r : Regs} (h : GprRel s.regs r.gpr) {w : Width} {o : Kraken.X64.ShiftCountExpr}
    {x : ShiftCount} (ho : countOf o = some x) (e : Sem.Env) (q : Std.Rco Int64) :
    x.masked (sizeOf w) e r = .ret (@Kraken.X64.ShiftCountExpr.interpMasked noLabels o s q w, r) := by
  match o, ho with
  | .cl, ho =>
    cases ho
    have h8 : X86.Bits.zext 8 (r.gpr.get .rcx) = (s.regs.get64 .rcx).take 8 := by rw [take_eq, h .rcx]; rfl
    show X86.Prog.ret (X86.Bits.field (X86.Bits.zext 8 (r.gpr.get .rcx)) 0 _, r) = _
    rw [h8, field_and]
    cases w <;> rfl
  | .imm8 (.int64 i), ho =>
    cases ho
    show X86.Prog.ret (X86.Bits.field (i.toBitVec.setWidth 8) 0 _, r) = _
    rw [field_and, ← take_eq]
    cases w <;> rfl

/-! ## The flags -/

/-- Rattle may leave CF undefined, but only if the count is at least the width. -/
theorem wp_loose_plain {p : X86.Profile} {e : Sem.Env} {r : Regs} {op : ShiftOp} (hop : op = .shl ∨ op = .shr) (n k : Nat)
    {Q : REnd (Bool × Regs) → Prop} (h : ∀ b, (b = true → n ≤ k) → Q (.ret (b, r))) : Wp p e (op.loose n k) r Q := by
  have : Wp p e (do return Nat.ble n k && (← Sem.quirk .longShiftFreesCarry)) r Q := by
    rw [wp_bind]
    refine wp_quirk _ fun b => ?_
    refine h _ fun hb => ?_
    simp only [Bool.and_eq_true] at hb
    exact Nat.le_of_ble_eq_true hb.1
  rcases hop with rfl | rfl <;> exact this

theorem shift_flags {n : Nat} {a x : BitVec n} {k : Nat} {carry freeC freeO : Bool} {f g : X86.Flags}
    (h : Agree (.af :: (if freeC then [X86.Flag.cf] else []) ++ (if freeO && k != 1 then [X86.Flag.of] else []))
      (resultFlags x (movedFlags a x carry f)) g) :
    (freeC = false → g.cf = carry) ∧ (k = 1 → g.of = (a.msb != x.msb)) ∧
      FlagsRel (StatusFlags.from_result x ⟨g.cf, g.af, g.of⟩) g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ⟨rfl, ?_, rfl, ?_, ?_, rfl⟩⟩
  · rintro rfl
    rcases h1 with h1 | h1
    · cases freeO <;> by_cases hk : k = 1 <;> simp [hk] at h1
    · exact h1
  · rintro rfl
    rcases h6 with h6 | h6
    · cases freeC <;> simp at h6
    · rw [h6, ← msb_eq, ← msb_eq]; rfl
  · rcases h2 with h2 | h2
    · cases freeC <;> cases freeO <;> by_cases hk : k = 1 <;> simp [hk] at h2
    · rw [h2]; exact (parity x).symm
  · rcases h4 with h4 | h4
    · cases freeC <;> cases freeO <;> by_cases hk : k = 1 <;> simp [hk] at h4
    · rw [h4]; rfl
  · rcases h5 with h5 | h5
    · cases freeC <;> cases freeO <;> by_cases hk : k = 1 <;> simp [hk] at h5
    · rw [h5]; exact (msb_eq x).symm

theorem shift_flags_up {w : Width} {a x : w.type} {k : Nat} {carry freeC freeO : Bool} {f g : X86.Flags}
    (h : Agree (.af :: (if freeC then [X86.Flag.cf] else []) ++ (if freeO && k != 1 then [X86.Flag.of] else []))
      (resultFlags (up x) (movedFlags (up a) (up x) carry f)) g) :
    (freeC = false → g.cf = carry) ∧ (k = 1 → g.of = (a.msb != x.msb)) ∧
      FlagsRel (StatusFlags.from_result x ⟨g.cf, g.af, g.of⟩) g := by
  cases w <;> exact shift_flags h

/-! ## Kraken's side: any flags that meet its conditions are allowed -/

section
variable {w : Width} (d : Kraken.X64.Reg w) (o : Kraken.X64.ShiftCountExpr) (s : MachineData) (q : Std.Rco Int64)
  (nx : MachineData → Kraken.X64.Effects) (jmp : Int64 → MachineData → Kraken.X64.Effects) {k : Nat} {e : KEnd}

theorem kallows_free {c : Prop} [Decidable c] {v x : Bool} {f : Bool → Kraken.X64.Effects} (hx : c → x = v)
    (h : KAllows (f x) e) : KAllows (if c then f v else .undefined f) e := by
  split
  · rename_i hc; rw [← hx hc]; exact h
  · exact ⟨x, h⟩

theorem kraken_shift_zero (hk : @Kraken.X64.ShiftCountExpr.interpMasked noLabels o s q w = 0)
    {op : Kraken.X64.Operation w} (hop : op = .shl (.reg d) o ∨ op = .shr (.reg d) o ∨ op = .sar (.reg d) o)
    (h : KAllows (nx (s.setReg d (s.regs.get d))) e) :
    KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w op q s nx jmp) e := by
  rcases hop with rfl | rfl | rfl <;>
    (simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp, hk]; exact h)

variable (hk : @Kraken.X64.ShiftCountExpr.interpMasked noLabels o s q w = k) (h0 : k ≠ 0) {cf af of : Bool}
include hk h0

theorem kraken_shl (hc : k < w.bits → cf = (s.regs.get d <<< (k - 1)).msb)
    (ho : k = 1 → of = ((s.regs.get d <<< k).msb != (s.regs.get d).msb))
    (h : KAllows (nx { s with
      regs := s.regs.set d (s.regs.get d <<< k)
      status := .from_result (s.regs.get d <<< k) ⟨cf, af, of⟩ }) e) :
    KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w (.shl (.reg d) o) q s nx jmp) e := by
  simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp, hk, beq_iff_eq, h0, ite_false]
  refine ⟨af, kallows_free hc (kallows_free ho ?_)⟩
  exact h

theorem kraken_shr (hc : k < w.bits → cf = (s.regs.get d).getLsbD (k - 1))
    (ho : k = 1 → of = (s.regs.get d).msb)
    (h : KAllows (nx { s with
      regs := s.regs.set d ((s.regs.get d).ushiftRight k)
      status := .from_result ((s.regs.get d).ushiftRight k) ⟨cf, af, of⟩ }) e) :
    KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w (.shr (.reg d) o) q s nx jmp) e := by
  simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp, hk, beq_iff_eq, h0, ite_false]
  refine ⟨af, kallows_free hc (kallows_free ho ?_)⟩
  exact h

theorem kraken_sar (hc : cf = ((s.regs.get d).sshiftRight (k - 1)).getLsbD 0) (ho : k = 1 → of = false)
    (h : KAllows (nx { s with
      regs := s.regs.set d ((s.regs.get d).sshiftRight k)
      status := .from_result ((s.regs.get d).sshiftRight k) ⟨cf, af, of⟩ }) e) :
    KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ w (.sar (.reg d) o) q s nx jmp) e := by
  subst hc
  simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp, hk, beq_iff_eq, h0, ite_false]
  refine ⟨af, kallows_free ho ?_⟩
  exact h

end

/-! ## The results and the last bit out -/

theorem shl_carry {n : Nat} (a : BitVec n) (k : Nat) (h0 : k ≠ 0) (h : k < n) :
    (Nat.ble k n && Bits.bit a (n - k)) = (a <<< (k - 1)).msb := by
  have h1 : (Nat.ble k n) = true := Nat.ble_eq_true_of_le (by omega)
  rw [h1, Bool.true_and, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  have h2 : n - 1 < n := by omega
  have h3 : ¬ n - 1 < k - 1 := by omega
  have h4 : n - 1 - (k - 1) = n - k := by omega
  simp [h2, h3, h4, Bits.bit]

theorem sar_carry {n : Nat} (hn : 0 < n) (a : BitVec n) (k : Nat) :
    Bits.bit a (min (k - 1) (n - 1)) = (a.sshiftRight (k - 1)).getLsbD 0 := by
  rw [BitVec.getLsbD_sshiftRight]
  by_cases h : k - 1 < n
  · have : min (k - 1) (n - 1) = k - 1 := by omega
    simp [this, h, Bits.bit, show ¬ n ≤ 0 by omega]
  · have : min (k - 1) (n - 1) = n - 1 := by omega
    simp [this, h, Bits.bit, show ¬ n ≤ 0 by omega, BitVec.msb_eq_getLsbD_last]

theorem shl_min {n : Nat} (a : BitVec n) (k : Nat) : a <<< min k n = a <<< k := by
  by_cases h : k ≤ n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), BitVec.shiftLeft_eq_zero (Nat.le_refl n), BitVec.shiftLeft_eq_zero (by omega)]

section
variable (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {w : Width}

/-- What all three have in common: the count is zero and only the register is written again, or it is not, and the new
value and flags from Rattle have to be allowed by Kraken. -/
theorem cover_shift (d : Kraken.X64.Reg w) {o : Kraken.X64.ShiftCountExpr} {x : ShiftCount} (ho : countOf o = some x)
    {op : ShiftOp} {kop : Kraken.X64.Operation w}
    (hop : (op = .shl ∧ kop = .shl (.reg d) o) ∨ (op = .shr ∧ kop = .shr (.reg d) o) ∨ (op = .sar ∧ kop = .sar (.reg d) o)) :
    Covers p c (.instr (.regular .W64 w kop))
      (.shift (.shift op (sizeOf w) (.inPlace (.reg (regOf d))) x .set)) len := by
  refine covers_op (run_shift _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Shift.run
  dsimp only
  rw [wp_bind]
  refine (wp_ret (masked_eq (r := fetched r len) hg ho _ ⟨pc, pc + Int64.ofNat len⟩)).2 ?_
  rw [next_ret]
  generalize hk : @Kraken.X64.ShiftCountExpr.interpMasked noLabels o s _ w = k
  unfold shiftWithFlags
  rw [wp_bind]
  refine (wp_ret (a := ()) (r' := fetched r len) (by cases x <;> cases (k != 0) <;> rfl)).2 ?_
  rw [next_ret, wp_bind]
  change Wp p _ (Ndd.modify (.inPlace (.reg (regOf d))) _) _ _
  by_cases h0 : k = 0
  · subst h0
    have hv : op.apply (up (s.regs.get d)) 0 = up (s.regs.get d) := by
      rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ShiftOp.apply, X86.Bits.sshiftRight]
    refine wp_modify (k := s.regs) hg d _ _ hv fun g hg' hh => ?_
    rw [next_ret]
    refine (wp_ret (a := ()) (r' := _) rfl).2 ?_
    refine goal_end (f := r.flags) rel hg' hh rel.flags rfl (kraken_shift_zero d o s _ _ _ hk ?_ rfl)
    rcases hop with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hk0 : (k != 0) = true := by simpa using h0
  have hw : 0 < w.bits := by cases w <;> decide
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hv : (ShiftOp.apply (up (s.regs.get d)) k .shl : Bits (sizeOf w).bits) = up (s.regs.get d <<< k) := by
      simp only [ShiftOp.apply, shl_min]; cases w <;> rfl
    refine wp_modify (k := s.regs) hg d _ _ hv fun g hg' hh => ?_
    rw [next_ret]
    dsimp only
    rw [hv, hk0]
    simp only [Sem.when, ite_true]
    rw [wp_bind]
    refine wp_loose_plain (.inl rfl) _ _ fun b hb => ?_
    rw [next_ret]
    refine wp_leaving _ _ _ _ fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := shift_flags_up hf
    refine goal_end rel hg' hh h3 hf.df (kraken_shl d o s _ _ _ hk h0 ?_ ?_ rfl)
    · intro hlt
      have : b = false := by
        cases b
        · rfl
        · have := hb rfl; rw [← bits_eq] at this; omega
      rw [h1 this, ← shl_carry _ _ h0 hlt]
      cases w <;> rfl
    · intro h; rw [h2 h]; exact bne_comm
  · have hv : (ShiftOp.apply (up (s.regs.get d)) k .shr : Bits (sizeOf w).bits) = up ((s.regs.get d).ushiftRight k) := by
      cases w <;> rfl
    refine wp_modify (k := s.regs) hg d _ _ hv fun g hg' hh => ?_
    rw [next_ret]
    dsimp only
    rw [hv, hk0]
    simp only [Sem.when, ite_true]
    rw [wp_bind]
    refine wp_loose_plain (.inr rfl) _ _ fun b hb => ?_
    rw [next_ret]
    refine wp_leaving _ _ _ _ fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := shift_flags_up hf
    refine goal_end rel hg' hh h3 hf.df (kraken_shr d o s _ _ _ hk h0 ?_ ?_ rfl)
    · intro hlt
      have : b = false := by
        cases b
        · rfl
        · have := hb rfl; rw [← bits_eq] at this; omega
      rw [h1 this]
      cases w <;> rfl
    · intro h
      rw [h2 h, h]
      have : ((s.regs.get d).ushiftRight 1).msb = false := by
        show ((s.regs.get d) >>> 1).msb = false
        rw [BitVec.msb_ushiftRight]; simp
      rw [this]; simp
  · have hv : (ShiftOp.apply (up (s.regs.get d)) k .sar : Bits (sizeOf w).bits) = up ((s.regs.get d).sshiftRight k) := by
      cases w <;> rfl
    refine wp_modify (k := s.regs) hg d _ _ hv fun g hg' hh => ?_
    rw [next_ret]
    dsimp only
    rw [hv, hk0]
    simp only [Sem.when, ite_true]
    rw [wp_bind]
    refine wp_shows _ fun b _ => ?_
    rw [next_ret]
    refine wp_leaving _ _ _ _ fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ := shift_flags_up hf
    refine goal_end rel hg' hh h3 hf.df (kraken_sar d o s _ _ _ hk h0 ?_ ?_ rfl)
    · rw [h1 rfl, ← sar_carry hw]
      cases w <;> rfl
    · intro h
      rw [h2 h, BitVec.msb_sshiftRight]; simp

end
end XForms
