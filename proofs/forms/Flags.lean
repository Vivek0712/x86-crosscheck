import Wp

/-!
# The flags of arithmetic: two ways to compute them

Kraken compares exact integers: CF is "the unsigned result is not the exact sum", OF the same for signed numbers,
AF the same for the low four bits. Rattle works on bits: CF and OF come from the top bits of the operands and the
result, AF from bit 4 of their exclusive or. The lemmas here show that both give the same flag, for every operand
and carry, at 8, 16, 32 and 64 bits.
-/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits)

/-- The widths of general registers. -/
def Wide (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

theorem msb_eq {n : Nat} (x : BitVec n) : Bits.msb x = x.msb := (BitVec.msb_eq_getLsbD_last x).symm

theorem bit_eq {n : Nat} (x : BitVec n) (i : Nat) : Bits.bit x i = decide (x.toNat / 2 ^ i % 2 = 1) := by
  show x.toNat.testBit i = _
  rw [Nat.testBit_eq_decide_div_mod_eq]

theorem toInt_eq {n : Nat} (x : BitVec n) : x.toInt = if 2 ^ n ≤ 2 * x.toNat then (x.toNat : Int) - (2 ^ n : Nat) else x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> split <;> first | rfl | omega

theorem bit_xor {n : Nat} (u v : BitVec n) (i : Nat) : Bits.bit (u ^^^ v) i = (Bits.bit u i ^^ Bits.bit v i) := BitVec.getLsbD_xor

theorem xor_true (a b : Bool) : (a ^^ b) = true ↔ (a = true ∧ ¬b = true) ∨ (¬a = true ∧ b = true) := by cases a <;> cases b <;> decide

/-! ## PF -/

theorem parity8 : ∀ y : BitVec 8,
    (((List.range 8).filter (Bits.bit y)).length % 2 == 0) = (y.cpop % 2 == BitVec.zero 8) := by decide +kernel

theorem parity {n : Nat} (x : BitVec n) :
    (((List.range 8).filter (Bits.bit x)).length % 2 == 0) = ((x.take 8).cpop % 2 == BitVec.zero 8) := by
  rw [← parity8]
  congr 3
  apply List.filter_congr
  intro i hi
  have : i < 8 := List.mem_range.1 hi
  simp [Bits.bit, BitVec.take, this]

/-! ## Sums and differences -/

section
variable {n : Nat} (w : Wide n) (a b x : BitVec n) (c : Bool)
include w

theorem sum_nat (h : x = a + b + BitVec.ofNat n c.toNat) :
    x.toNat < 2 ^ n ∧ a.toNat < 2 ^ n ∧ b.toNat < 2 ^ n ∧ c.toNat ≤ 1 ∧
      (x.toNat = a.toNat + b.toNat + c.toNat ∨ x.toNat + 2 ^ n = a.toNat + b.toNat + c.toNat) := by
  subst h
  refine ⟨BitVec.isLt _, a.isLt, b.isLt, c.toNat_le, ?_⟩
  have ha := a.isLt; have hb := b.isLt; have hc := c.toNat_le
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases w with rfl | rfl | rfl | rfl <;> omega

theorem dif_nat (h : x = a - b - BitVec.ofNat n c.toNat) :
    x.toNat < 2 ^ n ∧ a.toNat < 2 ^ n ∧ b.toNat < 2 ^ n ∧ c.toNat ≤ 1 ∧
      (x.toNat + b.toNat + c.toNat = a.toNat ∨ x.toNat + b.toNat + c.toNat = a.toNat + 2 ^ n) := by
  subst h
  refine ⟨BitVec.isLt _, a.isLt, b.isLt, c.toNat_le, ?_⟩
  have ha := a.isLt; have hb := b.isLt; have hc := c.toNat_le
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rcases w with rfl | rfl | rfl | rfl <;> omega

/-- Settle a flag equation: both sides are propositions about the numbers of the operands. -/
macro "flag_arith" w:ident h:ident : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5⟩ := $h
  simp only [bit_xor, msb_eq, BitVec.msb_or, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_not]
  simp only [bit_eq, BitVec.msb_eq_decide, toInt_eq, BitVec.unsigned, BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Bool.eq_iff_iff]
  try simp only [xor_true]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_decide]
  rcases $w:ident with h | h | h | h <;> subst h <;> omega))

/-! Rattle's way and Kraken's way, for a sum. -/

theorem sum_cf (h : x = a + b + BitVec.ofNat n c.toNat) :
    Bits.msb ((a &&& b) ||| ((a ||| b) &&& ~~~x)) = (x.unsigned != a.unsigned + b.unsigned + (c.toNat : Int)) := by
  have h := sum_nat w a b x c h
  flag_arith w h

theorem sum_af (h : x = a + b + BitVec.ofNat n c.toNat) :
    Bits.bit (a ^^^ b ^^^ x) 4 = ((x.take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned + (c.toNat : Int)) := by
  have h := sum_nat w a b x c h
  flag_arith w h

theorem sum_of (h : x = a + b + BitVec.ofNat n c.toNat) :
    Bits.msb ((a ^^^ x) &&& (b ^^^ x)) = (x.toInt != a.toInt + b.toInt + (c.toNat : Int)) := by
  have h := sum_nat w a b x c h
  flag_arith w h

/-! The same for a difference. -/

theorem dif_cf (h : x = a - b - BitVec.ofNat n c.toNat) :
    Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& x)) = (x.unsigned != a.unsigned - b.unsigned - (c.toNat : Int)) := by
  have h := dif_nat w a b x c h
  flag_arith w h

theorem dif_af (h : x = a - b - BitVec.ofNat n c.toNat) :
    Bits.bit (a ^^^ b ^^^ x) 4 = ((x.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned - (c.toNat : Int)) := by
  have h := dif_nat w a b x c h
  flag_arith w h

theorem dif_of (h : x = a - b - BitVec.ofNat n c.toNat) :
    Bits.msb ((a ^^^ b) &&& (a ^^^ x)) = (x.toInt != a.toInt - b.toInt - (c.toNat : Int)) := by
  have h := dif_nat w a b x c h
  flag_arith w h

end
end XForms
