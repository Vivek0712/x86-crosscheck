import Differences
import Bytes
/-! Reviewer's false statements of the form of the theorems: each pairs two instructions that are not the same, or
narrows Kraken. Every one must be refutable. Written without reading a template for these pairs. -/
set_option linter.unusedSimpArgs false
namespace XForms
open X86 (Bits Regs)
open X86.Insn
open Kraken.X64 (Width Reg64 Reg64s MachineData StatusFlags CondCode)

def cpu0 : X86.CpuModel := ⟨.intel, fun _ _ => ⟨0, 0, 0, 0⟩, fun _ n _ => 0#n, fun _ => true, fun _ => false, .absent⟩
abbrev P := X86.Vendor.intel.profile
def st (cf zf : Bool) : Regs := example64 (fun g => match g with
  | .rax => 0xffffffff80000005#64 | .rbx => 3#64 | .rcx => 7#64 | _ => 9#64) { noFlags with cf, zf }

/-- One path of Rattle and a boolean that tells its end from every end of Kraken. -/
theorem refute {d : Doppio.Bytes.Decoded} {i : X86.Instr} {len : Nat} {r : Regs} (mode : Mode r) (ins : Inside P i len r)
    {t : Regs} (path : RAllows P (rattle cpu0 i len r) (.ret t))
    (no : ∀ o', KAllows (kraken d (krakenOf r).data (krakenOf r).pc ((krakenOf r).pc + Int64.ofNat len)) o' →
      ¬ SameEnd (krakenOf r).data r (.ret t) o') : ¬ Covers P cpu0 d i len := fun h =>
  let ⟨o', hk, same⟩ := (h _ _ r (krakenOf_related r) mode ins).2 _ path
  no o' hk same

/-- 1. A wrong source register. -/
theorem wrong_register : ¬ Covers P cpu0 (.instr (.regular .W64 .W64 (.add (.reg (.low .rax _)) (.regOrMem (.reg (.low .rcx _))))))
    (.arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rbx)))) .set)) 3 := by
  refine refute (r := st false false) (example64_mode _ _) no_inside (.ret _) ?_
  intro o' hk same
  cases hk
  exact absurd (same.1.regs .rax) (by decide +kernel)

/-- 2. A 32-bit move for a 64-bit one: only the upper half tells them apart. -/
theorem wrong_width : ¬ Covers P cpu0 (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx _)) (.regOrMem (.reg (.low .rax _))))))
    (.move (.mov .b32 (.reg (.low .rbx) (.reg (.low .rax))))) 3 := by
  refine refute (r := st false false) (example64_mode _ _) ⟨(by intro a h; cases h), (by intro a b h; cases h)⟩ (.ret _) ?_
  intro o' hk same
  cases hk
  exact absurd (same.1.regs .rbx) (by decide +kernel)

/-- 3. A neighbouring condition: `cmovc` against `cmovbe`, told apart by ZF alone. -/
theorem wrong_condition : ¬ Covers P cpu0 (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rax _) (.reg (.low .rbx _)))))
    (.move (.cmovcc .belowOrEqual .b64 (.inPlace .rax) (.reg (.low .rbx)))) 4 := by
  refine refute (r := st false true) (example64_mode _ _) ⟨(by intro a h; cases h), (by intro a b h; cases h)⟩ (.ret _) ?_
  intro o' hk same
  cases hk
  exact absurd (same.1.regs .rax) (by decide +kernel)

/-- 4. `sbb` against `sub`, with CF set. -/
theorem borrow_forgotten : ¬ Covers P cpu0 (.instr (.regular .W64 .W64 (.sub (.reg (.low .rax _)) (.regOrMem (.reg (.low .rbx _))))))
    (.arithmetic (.withCarry .sbb .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rbx)))))) 3 := by
  refine refute (r := st true false) (example64_mode _ _) no_inside (.ret _) ?_
  intro o' hk same
  cases hk
  exact absurd (same.1.regs .rax) (by decide +kernel)

/-! 5. A jump one byte short (`.jcc .z 5` against `.jcc .equal .b64 4`): tried and NOT finished, the proof ran out of time. -/

/-! 6. Kraken with an undefined flag fixed. `KFixed` answers every open value with one value only. -/
def KFixed : Kraken.X64.Effects → KEnd → Prop
  | @Kraken.Effects.undefined _ _ inst cont, o => KFixed (cont (inst.from_hash 0)) o
  | .done m, o => o = .next m
  | .require_read_access _ ok, o | .require_write_access _ ok, o | .require_exec_access _ ok, o => KFixed (ok ()) o
  | _, o => o = .other

theorem fixed_flag_fails :
    let r := st false false
    let s := krakenOf r
    ∃ o, RAllows P (rattle cpu0 (.arithmetic (.test .b64 (.reg (.low .rax)) (.reg (.low .rax)))) 3 r) o ∧
      ∀ o', KFixed (kraken (.instr (.regular .W64 .W64 (.test (.reg (.low .rax _)) (.regOrMem (.reg (.low .rax _)))))) s.data s.pc
        (s.pc + 3)) o' → ¬ SameEnd s.data r o o' := by
  refine ⟨.ret _, .ask (q := .choice (.free .logic)) true (show X86.Policy.admits _ _ = true by decide)
    (.ask (q := .any 1) 1 (Nat.le_refl 1) (.ret _)), ?_⟩
  intro o' hk same
  cases hk
  exact absurd same.1.af (by decide +kernel)

/-! 7. Both decoders are functions of the bytes, so `BytesCovered` leaves no freedom in the pairing. -/
theorem pairing_forced {bs : List X86.Byte} (h : BytesCovered bs) (p : X86.Profile) (c : X86.CpuModel) (hc : c.has .cmov = true)
    {d : Doppio.Bytes.Decoded} {n : Nat} {i : X86.Instr} (hd : Doppio.Bytes.decode (bs.map BitVec.toNat) = some (d, n))
    (hi : X86.decodeBytes (dialect c) bs = some i) : n = bs.length ∧ Covers p c d i bs.length := by
  obtain ⟨d', i', h1, h2, h3⟩ := h p c hc
  rw [hd] at h1; rw [hi] at h2
  cases h1; cases h2; exact ⟨rfl, h3⟩

#print axioms wrong_register
#print axioms wrong_width
#print axioms wrong_condition
#print axioms borrow_forgotten
#print axioms fixed_flag_fails
#print axioms pairing_forced
end XForms
