import Flags

/-!
# Registers: reading and writing in both models

Any general register at any width, with ah, bh, ch and dh.
-/

set_option linter.unusedSimpArgs false

namespace XForms
open X86 (Bits Regs Sem)
open Kraken.X64 (Width Reg64 Reg64s)

def sizeOf : Width → X86.Size
  | .W8 => .b8 | .W16 => .b16 | .W32 => .b32 | .W64 => .b64

theorem bits_eq (w : Width) : w.bits = (sizeOf w).bits := by cases w <;> rfl

theorem wide (w : Width) : Wide w.bits := by cases w <;> simp [Wide]

/-- A Kraken value as a Rattle value of the same bits. -/
abbrev up {w : Width} (v : w.type) : Bits (sizeOf w).bits := BitVec.cast (bits_eq w) v

def regOf : {w : Width} → Kraken.X64.Reg w → X86.Insn.Reg (sizeOf w)
  | _, .low r _ => .low (gprOf r)
  | _, .ah => .high .ah
  | _, .bh => .high .bh
  | _, .ch => .high .ch
  | _, .dh => .high .dh

def GprRel (k : Reg64s) (t : X86.Table X86.Gpr (Bits 64)) : Prop := ∀ g, k.get64 g = t.get (gprOf g)

/-- The registers that Kraken does not have keep their values. -/
def HighKept (t u : X86.Table X86.Gpr (Bits 64)) : Prop := ∀ g : X86.Gpr, 16 ≤ g.number → u.get g = t.get g

theorem HighKept.refl (t : X86.Table X86.Gpr (Bits 64)) : HighKept t t := fun _ _ => rfl
theorem HighKept.trans {t u v : X86.Table X86.Gpr (Bits 64)} (h : HighKept t u) (h' : HighKept u v) : HighKept t v :=
  fun g hg => (h' g hg).trans (h g hg)

theorem gprOf_inj (a b : Reg64) : (gprOf a == gprOf b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem gprOf_low (a : Reg64) : (gprOf a).number < 16 := by cases a <;> decide

theorem get64_set64 (k : Reg64s) (a b : Reg64) (v : BitVec 64) :
    (k.set64 a v).get64 b = if b = a then v else k.get64 b := by cases a <;> cases b <;> rfl

/-- The write of a whole 64-bit register. -/
theorem GprRel.set64 {k : Reg64s} {t : X86.Table X86.Gpr (Bits 64)} (h : GprRel k t) (a : Reg64) (v : BitVec 64) :
    GprRel (k.set64 a v) (t.set (gprOf a) v) := by
  intro g
  rw [get64_set64, X86.Table.get_set, gprOf_inj, h g]
  by_cases hg : g = a <;> simp [hg]

theorem highKept_set (t : X86.Table X86.Gpr (Bits 64)) (a : Reg64) (v : BitVec 64) : HighKept t (t.set (gprOf a) v) := by
  intro g hg
  rw [X86.Table.get_set]
  have : g ≠ gprOf a := fun h => by have := gprOf_low a; rw [← h] at this; omega
  simp [this]

/-! ## Reading -/

theorem take_eq {n : Nat} (x : BitVec n) (m : Nat) : x.take m = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.take, hi]

theorem take_drop {n : Nat} (x : BitVec n) (lo m : Nat) (h : lo + m ≤ n) : (x.drop lo).take m = X86.Bits.slice x lo m := by
  ext i hi
  simp only [BitVec.take, BitVec.drop, X86.Bits.slice, X86.Bits.zext, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb',
    BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight]
  simp only [Nat.zero_add]
  have : i < n - lo := by omega
  simp [this]

theorem slice_zero (x : BitVec 64) (m : Nat) : X86.Bits.slice x 0 m = X86.Bits.zext m x := by
  simp [X86.Bits.slice]

theorem readReg_eq {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) {w : Width} (x : Kraken.X64.Reg w) (e : Sem.Env) :
    X86.Insn.readReg (regOf x) e r = .ret (up (k.get x), r) := by
  cases x with
  | low g =>
    show X86.Prog.ret (X86.Bits.zext (sizeOf w).bits (r.gpr.get (gprOf g)), r) = _
    rw [← h g]
    congr 2
    unfold Reg64s.get up
    simp only [Kraken.X64.Reg.base, Kraken.X64.Reg.offset]
    cases w <;> simp only [sizeOf, Width.bits, BitVec.cast_eq] <;> rw [take_drop _ _ _ (by decide), slice_zero] <;> rfl
  | ah | bh | ch | dh =>
    simp only [Reg64s.get, Kraken.X64.Reg.base, Kraken.X64.Reg.offset]
    rw [take_drop _ _ _ (by decide), h]
    rfl

/-! ## Writing -/

theorem splice_low {m : Nat} (old : BitVec 64) (v : BitVec m) (hm : m ≤ 64) :
    X86.Bits.splice old 0 v = old.replaceLow v := by
  ext i hi
  simp only [X86.Bits.splice, X86.Bits.slice, X86.Bits.zext, BitVec.replaceLow, BitVec.drop, BitVec.append_eq]
  simp only [BitVec.getElem_xor, BitVec.shiftLeft_zero, BitVec.ushiftRight_zero, BitVec.getElem_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  by_cases him : i < m
  · simp [him, BitVec.getLsbD_eq_getElem hi]
  · have h1 : i - m < 64 - m := by omega
    have h2 : m + (i - m) = i := by omega
    have h3 : v.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [him, h1, h2, h3, BitVec.getLsbD_eq_getElem hi]

theorem splice_high (old : BitVec 64) (v : BitVec 8) :
    X86.Bits.splice old 8 v = old.replaceLow (v ++ (old.take 8 : BitVec 8) : BitVec 16) := by
  ext i hi
  simp only [X86.Bits.splice, X86.Bits.slice, X86.Bits.zext, BitVec.replaceLow, BitVec.drop, BitVec.take, BitVec.append_eq]
  simp only [BitVec.getElem_xor, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · have : i < 16 := by omega
    simp [h8, this, BitVec.getLsbD_eq_getElem hi]
  · by_cases h16 : i < 16
    · have h1 : i - 8 < 8 := by omega
      have h2 : 8 + (i - 8) = i := by omega
      have h3 : i - 8 < 64 := by omega
      simp [h8, h16, h1, h2, h3, BitVec.getLsbD_eq_getElem hi]
    · have h1 : ¬ i - 8 < 8 := by omega
      have h2 : i - 16 < 48 := by omega
      have h3 : 16 + (i - 16) = i := by omega
      have h4 : v.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h8, h16, h1, h2, h3, h4, BitVec.getLsbD_eq_getElem hi]

theorem GprRel.write {k : Reg64s} {t : X86.Table X86.Gpr (Bits 64)} (h : GprRel k t) (a : Reg64) {v v' : BitVec 64}
    (hv : v = v') : GprRel (k.set64 a v) (t.set (gprOf a) v') := hv ▸ h.set64 a v

theorem set_low (k : Reg64s) (a : Reg64) {w : Width} (v : w.type) :
    k.set (.low a w) v = k.set64 a (if (sizeOf w).bits < 32 then X86.Bits.splice (k.get64 a) 0 (up v)
      else X86.Bits.zext 64 (up v)) := by
  cases w
  · exact congrArg (k.set64 a) (splice_low _ _ (by decide)).symm
  · exact congrArg (k.set64 a) (splice_low _ _ (by decide)).symm
  · rfl
  · exact congrArg (k.set64 a) (BitVec.setWidth_eq (x := (v : BitVec 64))).symm

theorem get_low8 (k : Reg64s) (a : Reg64) : k.get (.low a .W8) = (k.get64 a).take 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < 64 := by simp only [Width.bits] at hi; omega
  simp only [Reg64s.get, Kraken.X64.Reg.base, Kraken.X64.Reg.offset, BitVec.take, BitVec.drop, BitVec.getLsbD_extractLsb']
  simp [this]

/-- A write to any register of any width keeps the two register files related. -/
theorem writeReg_eq {k : Reg64s} {r : Regs} (h : GprRel k r.gpr) {w : Width} (x : Kraken.X64.Reg w) (v : w.type)
    (e : Sem.Env) : ∃ g, X86.Insn.writeReg (regOf x) (up v) e r = .ret ((), { r with gpr := g }) ∧
      GprRel (k.set x v) g ∧ HighKept r.gpr g := by
  have high (a : Reg64) (v : BitVec 8) :
      (k.get64 a).replaceLow (BitVec.append v (k.get (.low a .W8))) = X86.Bits.splice (r.gpr.get (gprOf a)) 8 v := by
    rw [get_low8, ← h a, splice_high]; rfl
  cases x with
  | low a =>
    refine ⟨r.gpr.set (gprOf a) (if (sizeOf w).bits < 32 then X86.Bits.splice (r.gpr.get (gprOf a)) 0 (up v)
      else X86.Bits.zext 64 (up v)), ?_, ?_, highKept_set _ _ _⟩
    · cases w <;> rfl
    · rw [← h a, set_low]
      exact h.set64 a _
  | ah => exact ⟨_, rfl, h.write .rax (high .rax v), highKept_set _ .rax _⟩
  | bh => exact ⟨_, rfl, h.write .rbx (high .rbx v), highKept_set _ .rbx _⟩
  | ch => exact ⟨_, rfl, h.write .rcx (high .rcx v), highKept_set _ .rcx _⟩
  | dh => exact ⟨_, rfl, h.write .rdx (high .rdx v), highKept_set _ .rdx _⟩

end XForms
