import Basic

/-! # MUL, IMUL, DIV, BSWAP and BSR -/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open X86.Insn
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags)

theorem setWidth_ofInt {n m : Nat} (h : n ≤ m) (i : Int) : (BitVec.ofInt m i).setWidth n = BitVec.ofInt n i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hm : ((2 ^ m : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos m; omega
  have hn : ((2 ^ n : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos n; omega
  have h1 := Int.toNat_of_nonneg (Int.emod_nonneg i hm)
  have h2 := Int.toNat_of_nonneg (Int.emod_nonneg i hn)
  apply Int.ofNat_inj.1
  rw [h2, Int.natCast_emod, h1]
  exact Int.emod_emod_of_dvd i (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 h))

/-! ## Products -/

section
variable {n : Nat} (a b : BitVec n)

theorem two_pow_double (n : Nat) : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [Nat.two_mul, Nat.pow_add]

theorem product_nat : BitVec.toNat (Sign.unsigned.product a b) = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hab : a.toNat * b.toNat < 2 ^ (2 * n) := by
    rw [two_pow_double]; exact Nat.mul_lt_mul'' ha hb
  have hn : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  show ((BitVec.setWidth (2 * n) a) * (BitVec.setWidth (2 * n) b)).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hn),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb hn), Nat.mod_eq_of_lt hab]

theorem mul_low : X86.Bits.slice (Sign.unsigned.product a b) 0 n = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [X86.Bits.slice, X86.Bits.zext, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, product_nat, BitVec.toNat_mul]

theorem mul_high : X86.Bits.slice (Sign.unsigned.product a b) n n = BitVec.ofInt n ((a.unsigned * b.unsigned) >>> n) := by
  apply BitVec.eq_of_toNat_eq
  have h : (a.unsigned * b.unsigned) >>> n = ((a.toNat * b.toNat / 2 ^ n : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow]; simp [BitVec.unsigned]
  rw [h, BitVec.ofInt_natCast]
  simp only [X86.Bits.slice, X86.Bits.zext, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, product_nat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]

theorem overflows_unsigned {m : Nat} (x : BitVec m) (_ : n ≤ m) :
    Sign.unsigned.overflows n x = decide (x.toNat % 2 ^ n ≠ x.toNat) := by
  have hx := x.isLt
  have h1 : x.toNat % 2 ^ n < 2 ^ m := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  rw [Bool.eq_iff_iff]
  simp only [Sign.overflows, Sign.extend, X86.Bits.zext, bne_iff_ne, ne_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1]

theorem mul_overflow : ((a * b).unsigned != a.unsigned * b.unsigned) =
    Sign.unsigned.overflows n (Sign.unsigned.product a b) := by
  rw [overflows_unsigned _ (by omega), product_nat, Bool.eq_iff_iff]
  simp only [BitVec.unsigned, BitVec.toNat_mul, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor <;> intro h h' <;> apply h
  · rw [h']; simp
  · exact_mod_cast h'

theorem signed_product : Sign.signed.product a b = BitVec.ofInt (2 * n) (a.toInt * b.toInt) := by
  show BitVec.signExtend (2 * n) a * BitVec.signExtend (2 * n) b = _
  rw [BitVec.ofInt_mul]
  rfl

theorem imul_low : X86.Bits.slice (Sign.signed.product a b) 0 n = a * b := by
  rw [signed_product]
  show BitVec.setWidth n (BitVec.ofInt (2 * n) (a.toInt * b.toInt) >>> 0) = _
  rw [BitVec.ushiftRight_zero, setWidth_ofInt (by omega), BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem product_int (hn : 0 < n) : BitVec.toInt (Sign.signed.product a b) = a.toInt * b.toInt := by
  rw [signed_product]
  show (BitVec.ofInt (2 * n) (a.toInt * b.toInt)).toInt = _
  rw [BitVec.toInt_ofInt]
  have a1 := BitVec.two_mul_toInt_lt (x := a); have a2 := BitVec.le_two_mul_toInt (x := a)
  have b1 := BitVec.two_mul_toInt_lt (x := b); have b2 := BitVec.le_two_mul_toInt (x := b)
  have hA : (a.toInt).natAbs ≤ 2 ^ (n - 1) := by
    have : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
      rw [show (2:Int) * 2 ^ (n-1) = 2 ^ (n - 1 + 1) by rw [Int.pow_succ, Int.mul_comm]]; congr 1; omega
    have h3 : ((2 ^ (n - 1) : Nat) : Int) = 2 ^ (n - 1) := by simp
    omega
  have hB : (b.toInt).natAbs ≤ 2 ^ (n - 1) := by
    have : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
      rw [show (2:Int) * 2 ^ (n-1) = 2 ^ (n - 1 + 1) by rw [Int.pow_succ, Int.mul_comm]]; congr 1; omega
    have h3 : ((2 ^ (n - 1) : Nat) : Int) = 2 ^ (n - 1) := by simp
    omega
  have hAB : (a.toInt * b.toInt).natAbs ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hA hB
  have hp : 2 ^ (2 * n) = 4 * (2 ^ (n - 1) * 2 ^ (n - 1)) := by
    rw [two_pow_double, show 2 ^ n = 2 ^ (n - 1) * 2 by rw [← Nat.pow_succ]; congr 1; omega]; 
    generalize 2 ^ (n - 1) = u
    rw [show 4 = 2 * 2 from rfl]; ac_rfl
  have hpos : 0 < 2 ^ (n - 1) * 2 ^ (n - 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [hp]
  apply Int.bmod_eq_of_le <;> omega

theorem imul_overflow (hn : 0 < n) : ((a * b).signed != a.signed * b.signed) =
    Sign.signed.overflows n (Sign.signed.product a b) := by
  have h1 : X86.Bits.zext n (Sign.signed.product a b) = a * b := by
    rw [← imul_low]; simp [X86.Bits.slice]
  rw [Bool.eq_iff_iff]
  simp only [Sign.overflows, h1, Sign.extend, X86.Bits.sext, bne_iff_ne, ne_eq, BitVec.signed]
  rw [← BitVec.toInt_inj, product_int a b hn, BitVec.toInt_signExtend_of_le (by omega)]

end

theorem pos_bits (w : Width) : 0 < w.bits := by cases w <;> decide

theorem product_flags {cf : Bool} {f g : X86.Flags} (h : Agree [.pf, .af, .zf, .sf] ((fun f => { f with cf := cf, of := cf }) f) g) :
    FlagsRel ⟨cf, g.pf, g.af, g.zf, g.sf, cf⟩ g := by
  obtain ⟨h1, _, _, _, _, h6, _⟩ := h
  simp at h1 h6
  exact ⟨h1.symm, rfl, rfl, rfl, rfl, h6.symm⟩

section
variable (p : X86.Profile) (c : X86.CpuModel) (len : Nat)

theorem wp_lowProduct {e : Sem.Env} {r : Regs} {z : X86.Size16Up} (a b : (wOf z).type)
    {Q : REnd (Bits z.size.bits × Regs) → Prop}
    (h : ∀ f, FlagsRel ⟨(a * b).signed != a.signed * b.signed, f.pf, f.af, f.zf, f.sf, (a * b).signed != a.signed * b.signed⟩ f →
      f.df = r.flags.df → Q (.ret (upz (a * b), { r with flags := f }))) :
    Wp p e (lowProduct .set (upz a) (upz b)) r Q := by
  unfold lowProduct
  dsimp only
  rw [wp_bind]
  refine wp_leaving _ _ _ _ fun f hf => ?_
  have ho : ((a * b).signed != a.signed * b.signed) =
      Sign.signed.overflows z.size.bits (Sign.signed.product (upz a) (upz b)) := by
    rw [imul_overflow _ _ (pos_bits _)]; cases z <;> rfl
  have hr : X86.Bits.slice (Sign.signed.product (upz a) (upz b)) 0 z.size.bits = upz (a * b) := by
    rw [imul_low]; cases z <;> rfl
  rw [next_ret, wp_pure, hr]
  refine h f ?_ hf.df
  rw [ho]
  exact product_flags hf

theorem cover_imul2 {z : X86.Size16Up} (a b : Reg64) :
    Covers p c (.instr (.regular .W64 (wOf z) (.imul none (.reg (.low a _)) (.regOrMem (.reg (.low b _))))))
      (.arithmetic (.imul z (.inPlace (gprOf a)) (.reg (.low (gprOf b))) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Arithmetic.run
  dsimp only [RegMem.read, Ndd.left, Ndd.write]
  rw [wp_bind, wp_readGpr (k := s.regs) hg z a, next_ret, wp_bind]
  refine (wp_readGpr (k := s.regs) hg z b).2 ?_
  rw [next_ret, wp_bind]
  refine wp_lowProduct p _ _ fun f hf hd => ?_
  rw [next_ret]
  refine wp_writeGpr (k := s.regs) (r := { fetched r len with flags := f }) hg z a _ fun g hg' hh => ?_
  refine goal_end (f := f) rel hg' hh hf hd ?_
  simp only [Kraken.X64.Operation.interp]
  exact ⟨f.sf, f.zf, f.af, f.pf, rfl⟩

theorem cover_imul3 {z : X86.Size16Up} (a b : Reg64) (i : Int64) :
    Covers p c (.instr (.regular .W64 (wOf z) (.imul (some (.reg (.low a _))) (.reg (.low b _)) (.imm (.int64 i)))))
      (.arithmetic (.imulImm z (gprOf a) (.reg (.low (gprOf b))) (i.toBitVec.setWidth _) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Arithmetic.run
  dsimp only [RegMem.read]
  rw [wp_bind]
  refine (wp_readGpr (k := s.regs) hg z b).2 ?_
  rw [next_ret, wp_bind]
  have hi : (i.toBitVec.setWidth z.size.bits) = upz (i.toBitVec.setWidth (wOf z).bits) := by cases z <;> rfl
  rw [hi]
  refine wp_lowProduct p _ _ fun f hf hd => ?_
  rw [next_ret]
  refine wp_writeGpr (k := s.regs) (r := { fetched r len with flags := f }) hg z a _ fun g hg' hh => ?_
  refine goal_end (f := f) rel hg' hh hf hd ?_
  simp only [Kraken.X64.Operation.interp]
  exact ⟨f.sf, f.zf, f.af, f.pf, rfl⟩

theorem upperHalf_eq (z : X86.Size16Up) : upperHalf z.size = .low (gprOf .rdx) := by cases z <;> rfl

theorem cover_mul {z : X86.Size16Up} (a : Reg64) :
    Covers p c (.instr (.regular .W64 (wOf z) (.mul (.reg (.low a _)))))
      (.arithmetic (.mul .unsigned z.size (.reg (.low (gprOf a))) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Arithmetic.run
  dsimp only [RegMem.read]
  rw [wp_bind]
  refine (wp_readGpr (k := s.regs) hg z .rax).2 ?_
  rw [next_ret, wp_bind]
  refine (wp_readGpr (k := s.regs) hg z a).2 ?_
  rw [next_ret, wp_bind]
  generalize hx : s.regs.get (.low .rax (wOf z)) = x
  generalize hy : s.regs.get (.low a (wOf z)) = y
  have h1 : X86.Bits.slice (Sign.unsigned.product (upz x) (upz y)) 0 z.size.bits = upz (x * y) := by
    rw [mul_low]; cases z <;> rfl
  have h2 : X86.Bits.slice (Sign.unsigned.product (upz x) (upz y)) z.size.bits z.size.bits =
      upz (BitVec.ofInt (wOf z).bits ((x.unsigned * y.unsigned) >>> (wOf z).bits)) := by
    rw [mul_high]; cases z <;> rfl
  have h3 : ((x * y).unsigned != x.unsigned * y.unsigned) =
      Sign.unsigned.overflows z.size.bits (Sign.unsigned.product (upz x) (upz y)) := by
    rw [mul_overflow]; cases z <;> rfl
  rw [h1, h2, upperHalf_eq]
  refine wp_writeGpr (k := s.regs) hg z .rax _ fun g hg' hh => ?_
  rw [next_ret, wp_bind]
  refine wp_writeGpr (r := { fetched r len with gpr := g }) hg' z .rdx _ fun g' hg'' hh' => ?_
  rw [next_ret]
  refine wp_leaving _ _ _ _ fun f hf => ?_
  rw [← h3] at hf
  refine goal_end rel hg'' (hh.trans hh') (product_flags hf) hf.df ?_
  simp only [Kraken.X64.Operation.interp]
  have h8 : (wOf z == Width.W8) = false := by cases z <;> rfl
  rw [h8, ← hx, ← hy]
  exact ⟨f.sf, f.zf, f.af, f.pf, rfl⟩

theorem zero_nat {n : Nat} (x : BitVec n) : (x.toNat == 0) = (x == 0) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← BitVec.toNat_inj]; simp

/-! ## Division -/

theorem div_overflow {n m : Nat} (q : BitVec m) (h : n ≤ m) :
    ((BitVec.ofNat n q.toNat).toNat != q.toNat) = Sign.unsigned.overflows n q := by
  rw [overflows_unsigned q h, Bool.eq_iff_iff]
  simp only [BitVec.toNat_ofNat, bne_iff_ne, decide_eq_true_eq]

theorem pair_nat {n : Nat} (a b : BitVec n) : (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt b.isLt]

theorem magnitude_nat {n m : Nat} (x : BitVec n) (h : n ≤ m) : (Sign.unsigned.magnitude m x).toNat = x.toNat := by
  show (BitVec.setWidth m x).toNat = _
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

/-- Rattle's quotient and remainder, of numbers one bit wider than the dividend. -/
def quotient {n : Nat} (a : BitVec (n + n)) (b : BitVec n) : BitVec (2 * n + 1) :=
  negateIf (Sign.unsigned.negative a != Sign.unsigned.negative b)
    (Sign.unsigned.magnitude (2 * n + 1) a / Sign.unsigned.magnitude (2 * n + 1) b)

def remainder {n : Nat} (a : BitVec (n + n)) (b : BitVec n) : BitVec (2 * n + 1) :=
  negateIf (Sign.unsigned.negative a) (Sign.unsigned.magnitude (2 * n + 1) a % Sign.unsigned.magnitude (2 * n + 1) b)

theorem quotient_nat {n : Nat} (a : BitVec (n + n)) (b : BitVec n) : (quotient a b).toNat = a.toNat / b.toNat := by
  show (BitVec.udiv (Sign.unsigned.magnitude (2 * n + 1) a) (Sign.unsigned.magnitude (2 * n + 1) b)).toNat = _
  rw [BitVec.udiv_eq, BitVec.toNat_udiv]
  exact congr (congrArg _ (magnitude_nat a (by omega))) (magnitude_nat b (by omega))

theorem remainder_nat {n : Nat} (a : BitVec (n + n)) (b : BitVec n) : (remainder a b).toNat = a.toNat % b.toNat := by
  show (BitVec.umod (Sign.unsigned.magnitude (2 * n + 1) a) (Sign.unsigned.magnitude (2 * n + 1) b)).toNat = _
  rw [BitVec.umod_eq, BitVec.toNat_umod]
  exact congr (congrArg _ (magnitude_nat a (by omega))) (magnitude_nat b (by omega))

theorem zext_nat {n m : Nat} (x : BitVec m) : X86.Bits.zext n x = BitVec.ofNat n x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp [X86.Bits.zext]

theorem kraken_div {z : X86.Size16Up} (a : Reg64) (s : MachineData) (q : Std.Rco Int64) (nx : MachineData → Kraken.X64.Effects)
    (jmp : Int64 → MachineData → Kraken.X64.Effects) :
    @Kraken.X64.Operation.interp noLabels ⟨.W64⟩ (wOf z) (.div (.reg (.low a _))) q s nx jmp =
      let b := s.regs.get (.low a (wOf z))
      let n := (s.regs.get (.low .rdx (wOf z))).toNat * 2 ^ (wOf z).bits + (s.regs.get (.low .rax (wOf z))).toNat
      if b == 0 || (BitVec.ofNat (wOf z).bits (n / b.toNat)).toNat != n / b.toNat then .divide_error else
        .undefined fun (status : StatusFlags) =>
          nx { (s.setReg (.low .rax (wOf z)) (.ofNat _ (n / b.toNat))).setReg (.low .rdx (wOf z)) (.ofNat _ (n % b.toNat)) with
            status } := by
  cases z <;> rfl

/-- Both models divide the same number, fault on the same inputs, and leave all flags undefined. -/
theorem cover_div {z : X86.Size16Up} (a : Reg64) :
    Covers p c (.instr (.regular .W64 (wOf z) (.div (.reg (.low a _)))))
      (.arithmetic (.div .unsigned z.size (.reg (.low (gprOf a))) .set)) len := by
  refine covers_op (run_arith _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal Arithmetic.run
  rw [kraken_div]
  dsimp only [RegMem.read]
  rw [upperHalf_eq, wp_bind]
  refine (wp_readGpr (k := s.regs) hg z .rdx).2 ?_
  rw [next_ret, wp_bind]
  refine (wp_readGpr (k := s.regs) hg z .rax).2 ?_
  rw [next_ret, wp_bind]
  refine (wp_readGpr (k := s.regs) hg z a).2 ?_
  rw [next_ret]
  generalize hd : s.regs.get (.low .rdx (wOf z)) = d
  generalize hx : s.regs.get (.low .rax (wOf z)) = x
  generalize hy : s.regs.get (.low a (wOf z)) = y
  change Wp p _ (do
    Sem.raiseIf ((upz y).toNat == 0 || Sign.unsigned.overflows z.size.bits (quotient (upz d ++ upz x) (upz y))) .divideError
    writeGpr z.size (gprOf .rax) (X86.Bits.zext z.size.bits (quotient (upz d ++ upz x) (upz y)))
    writeGpr z.size (gprOf .rdx) (X86.Bits.zext z.size.bits (remainder (upz d ++ upz x) (upz y)))
    FlagEffect.write (undefinedFlags .div _) .set) (fetched r len) _
  have hN : (upz d ++ upz x : BitVec (z.size.bits + z.size.bits)).toNat = d.toNat * 2 ^ (wOf z).bits + x.toNat := by
    cases z <;> exact pair_nat _ _
  have hq := quotient_nat (upz d ++ upz x) (upz y)
  have hr := remainder_nat (upz d ++ upz x) (upz y)
  rw [hN] at hq hr
  change _ = _ / y.toNat at hq
  change _ = _ % y.toNat at hr
  generalize d.toNat * 2 ^ (wOf z).bits + x.toNat = N at hq hr ⊢
  have hc : ((upz y).toNat == 0 || Sign.unsigned.overflows z.size.bits (quotient (upz d ++ upz x) (upz y))) =
      (y == 0 || (BitVec.ofNat (wOf z).bits (N / y.toNat)).toNat != N / y.toNat) := by
    rw [← div_overflow _ (by omega), hq]
    congr 1
    cases z <;> rfl
  have e1 : X86.Bits.zext z.size.bits (quotient (upz d ++ upz x) (upz y)) = upz (BitVec.ofNat (wOf z).bits (N / y.toNat)) := by
    rw [zext_nat, hq]; cases z <;> rfl
  have e2 : X86.Bits.zext z.size.bits (remainder (upz d ++ upz x) (upz y)) = upz (BitVec.ofNat (wOf z).bits (N % y.toNat)) := by
    rw [zext_nat, hr]; cases z <;> rfl
  rw [hc, e1, e2, wp_bind]
  cases y == 0 || (BitVec.ofNat (wOf z).bits (N / y.toNat)).toNat != N / y.toNat
  · refine (wp_ret (a := ()) (r' := fetched r len) rfl).2 ?_
    rw [next_ret, wp_bind]
    refine wp_writeGpr (k := s.regs) hg z .rax _ fun g hg' hh => ?_
    rw [next_ret, wp_bind]
    refine wp_writeGpr (r := { fetched r len with gpr := g }) hg' z .rdx _ fun g' hg'' hh' => ?_
    rw [next_ret]
    refine wp_leaving _ _ _ _ fun f hf => ?_
    exact ⟨_, ⟨⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩, rfl⟩,
      finish rel len hg'' (hh.trans hh') ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hf.df⟩
  · exact ⟨.divide, rfl, trivial⟩

/-! ## BSWAP -/

theorem cat {m : Nat} (hi : BitVec m) (lo : BitVec 8) : lo.toNat + 2 ^ 8 * hi.toNat = (hi ++ lo).toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]; omega

theorem drop_lane {n : Nat} (x : BitVec n) (lo : Nat) : X86.Bits.slice x lo 8 = x.extractLsb' lo 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [X86.Bits.slice, X86.Bits.zext, hi]

/-- The byte swaps as Kraken writes them. -/
def swap32 (x : BitVec 32) : BitVec 32 :=
  (x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.drop 24).setWidth 32

def swap64 (x : BitVec 64) : BitVec 64 :=
  (x.take 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 32 8 ++
    x.extractLsb' 40 8 ++ x.extractLsb' 48 8 ++ x.drop 56).setWidth 64

theorem bswap32 (x : BitVec 32) : reverseLanes 8 x = swap32 x := by
  show BitVec.ofNat 32 ((X86.Bits.slice x 24 8).toNat + 2 ^ 8 * ((X86.Bits.slice x 16 8).toNat + 2 ^ 8 *
    ((X86.Bits.slice x 8 8).toNat + 2 ^ 8 * ((X86.Bits.slice x 0 8).toNat + 2 ^ 8 * 0)))) = _
  rw [Nat.mul_zero, Nat.add_zero, cat, cat, cat, BitVec.ofNat_toNat]
  simp only [drop_lane]
  rfl

theorem bswap64 (x : BitVec 64) : reverseLanes 8 x = swap64 x := by
  show BitVec.ofNat 64 ((X86.Bits.slice x 56 8).toNat + 2 ^ 8 * ((X86.Bits.slice x 48 8).toNat + 2 ^ 8 *
    ((X86.Bits.slice x 40 8).toNat + 2 ^ 8 * ((X86.Bits.slice x 32 8).toNat + 2 ^ 8 *
    ((X86.Bits.slice x 24 8).toNat + 2 ^ 8 * ((X86.Bits.slice x 16 8).toNat + 2 ^ 8 *
    ((X86.Bits.slice x 8 8).toNat + 2 ^ 8 * ((X86.Bits.slice x 0 8).toNat + 2 ^ 8 * 0)))))))) = _
  rw [Nat.mul_zero, Nat.add_zero, cat, cat, cat, cat, cat, cat, cat, BitVec.ofNat_toNat]
  simp only [drop_lane]
  rfl

theorem cover_bswap32 (a : Reg64) :
    Covers p c (.instr (.regular .W64 .W32 (.bswap (.low a _)))) (.move (.bswap .b32 (gprOf a))) len := by
  refine covers_op (run_move _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  change Wp p _ (do writeGpr X86.Size16Up.b32.size (gprOf a) (reverseLanes 8 (← readGpr X86.Size16Up.b32.size (gprOf a)))) _ _
  rw [wp_bind, wp_readGpr (k := s.regs) hg .b32 a, next_ret]
  rw [show reverseLanes 8 (upz (z := .b32) (s.regs.get (.low a (wOf .b32)))) = upz (z := .b32) (swap32 (s.regs.get (.low a (wOf .b32)))) from bswap32 _]
  refine wp_writeGpr (k := s.regs) hg .b32 a _ fun g hg' hh => ?_
  exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)

theorem cover_bswap64 (a : Reg64) :
    Covers p c (.instr (.regular .W64 .W64 (.bswap (.low a _)))) (.move (.bswap .b64 (gprOf a))) len := by
  refine covers_op (run_move _) fun s pc r rel _ _ => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  change Wp p _ (do writeGpr X86.Size16Up.b64.size (gprOf a) (reverseLanes 8 (← readGpr X86.Size16Up.b64.size (gprOf a)))) _ _
  rw [wp_bind, wp_readGpr (k := s.regs) hg .b64 a, next_ret]
  rw [show reverseLanes 8 (upz (z := .b64) (s.regs.get (.low a (wOf .b64)))) = upz (z := .b64) (swap64 (s.regs.get (.low a (wOf .b64)))) from bswap64 _]
  refine wp_writeGpr (k := s.regs) hg .b64 a _ fun g hg' hh => ?_
  exact goal_end (f := r.flags) rel hg' hh rel.flags rfl (by simp only [Kraken.X64.Operation.interp]; exact rfl)

/-! ## BSR -/

theorem last_set {n : Nat} (w : Wide n) (x : BitVec n) (h : x ≠ 0) :
    BitVec.ofNat n (Half.high.firstSet x) = BitVec.ofNat n (n - 1) - x.clz := by
  have h0 : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  have hl : x.toNat.log2 < n := (Nat.log2_lt h0).2 x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_clz, ite_eq_right h]
  show (BitVec.ofNat n x.toNat.log2).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize x.toNat.log2 = u at hl ⊢
  rcases w with rfl | rfl | rfl | rfl <;> omega

/-- After BSR only ZF is known, whatever the processor does with the others. -/
theorem wp_scanFlags {e : Sem.Env} {r : Regs} {n : Nat} (u : X86.ChipResult) (x : BitVec n) {Q : REnd (Unit × Regs) → Prop}
    (h : ∀ f : X86.Flags, f.zf = (x.toNat == 0) → f.df = r.flags.df → Q (.ret ((), { r with flags := f }))) :
    Wp p e (setScanFlags u x) r Q := by
  unfold setScanFlags
  dsimp only
  rw [wp_bind]
  refine (wp_ret (a := ()) (r' := { r with flags := r.flags.set (x.toNat == 0) .zf }) rfl).2 ?_
  rw [next_ret, wp_bind]
  refine wp_quirk _ fun b => ?_
  rw [next_ret]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    unfold Sem.unlessShown
    rw [wp_bind]
    refine wp_shows _ fun b _ => ?_
    rw [next_ret]
    cases b
    · simp only [Sem.when, Bool.not_false, ite_true]
      rw [wp_bind]
      refine (wp_ret (a := ()) (r' := { r with flags := X86.Flags.only .zf (x.toNat == 0) (r.flags.set (x.toNat == 0) .zf) })
        rfl).2 ?_
      rw [next_ret]
      refine wp_undefine _ _ _ _ fun g hg => ?_
      refine h g ?_ hg.df
      have := hg.zf
      simp at this
      exact this
    · exact h _ rfl rfl
  · simp only [ite_true]
    refine wp_undefine _ _ _ _ fun g hg => ?_
    refine h g ?_ hg.df
    have := hg.zf
    simp at this
    exact this

/-- BSR of a register. For 32 bits and a zero source this needs `Inside`: see `Differences.lean`. -/
theorem cover_bsr {z : X86.Size16Up} (a b : Reg64) :
    Covers p c (.instr (.regular .W64 (wOf z) (.bsr (.low a _) (.reg (.low b _)))))
      (.bitOps (.scan .high z (gprOf a) (.reg (.low (gprOf b))))) len := by
  refine covers_op (run_bitOps _) fun s pc r rel _ inside => ?_
  have hg : GprRel s.regs (fetched r len).gpr := rel.regs
  unfold Goal BitOps.run
  dsimp only [RegMem.read]
  rw [wp_bind]
  refine (wp_readGpr (k := s.regs) hg z b).2 ?_
  rw [next_ret, wp_bind]
  unfold writeIndex
  rw [wp_bind, wp_readGpr (k := s.regs) hg z a, next_ret]
  generalize hx : s.regs.get (.low b (wOf z)) = x
  have hz : ((upz x).toNat == 0) = (x == 0) := zero_nat x
  cases h0 : x == 0
  · rw [hz, h0]
    simp only [Bool.false_eq_true, ite_false]
    have hne : x ≠ 0 := by simpa using h0
    have hv : BitVec.ofNat z.size.bits (Half.high.firstSet (upz x)) =
        upz (BitVec.ofNat (wOf z).bits ((wOf z).bits - 1) - x.clz) := by
      rw [← last_set (wide _) x hne]; cases z <;> rfl
    refine Eq.mpr (congrArg (fun v => Wp p _ (writeGpr z.size (gprOf a) v) _ _) hv) ?_
    refine wp_writeGpr (k := s.regs) hg z a _ fun g hg' hh => ?_
    rw [next_ret]
    refine wp_scanFlags p _ _ fun f hf hd => ?_
    rw [hz, h0] at hf
    refine goal_end (st := ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩) rel hg' hh ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hd ?_
    simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]
    rw [hx]
    refine ⟨⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩, ?_⟩
    rw [h0, hf]
    exact rfl
  · rw [hz, h0]
    simp only [ite_true]
    have key : Next p ⟨c, r⟩ (fun _ : Unit => setScanFlags .bsr (upz x)) (fun o =>
        ∃ o', KAllows (@Kraken.X64.Operation.interp noLabels ⟨.W64⟩ (wOf z) (.bsr (.low a _) (.reg (.low b _)))
          ⟨pc, pc + Int64.ofNat len⟩ s (fun data => .done ⟨data, pc + Int64.ofNat len⟩)
          (fun target data => .done ⟨data, target⟩)) o' ∧
          SameEnd s r (match o with | .ret x => .ret x.2 | .exit x => .exit x) o') (.ret ((), fetched r len)) := by
      rw [next_ret]
      refine wp_scanFlags p _ _ fun f hf hd => ?_
      rw [hz, h0] at hf
      refine goal_end (g := r.gpr) (st := ⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩) rel rel.regs (.refl _)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hd ?_
      simp only [Kraken.X64.Operation.interp, Kraken.X64.RegOrMem.interp]
      rw [hx]
      refine ⟨⟨f.cf, f.pf, f.af, f.zf, f.sf, f.of⟩, ?_⟩
      rw [h0, hf]
      exact rfl
    cases z
    · exact key
    · -- The one place where the models differ: here `Inside` says that the choice is not open.
      change Wp p _ (do Sem.when (← Sem.shows .zeroScanClearsUpperHalf) _) _ _
      rw [wp_bind]
      refine wp_shows _ fun b' hb' => ?_
      rw [next_ret]
      cases b'
      · exact key
      · refine absurd ?_ (inside.scan _ _ rfl hb')
        have hx' : x = 0#32 := eq_of_beq h0
        rw [← hx', ← hx]
        have := readReg_eq hg (.low b .W32) ⟨c, r⟩
        have := congrArg (fun t => match t with | X86.Prog.ret (v, _) => v | _ => 0#32) this
        exact this
    · exact key

end
end XForms
