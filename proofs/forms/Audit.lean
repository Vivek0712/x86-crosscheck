import Differences
import FormsImm
import FormsOne
import FormsTwo1
import FormsTwo2
import FormsTwo3
import FormsTwo4
import FormsTwo5
import FormsAddress

/-!
# The audit

Pins the statements that are claimed, then prints the axioms of every theorem of these files. It is an error if a theorem
rests on anything but `propext`, `Classical.choice` and `Quot.sound`, so `sorry`, `native_decide` and `bv_decide` are errors.
-/

namespace XForms

-- The statements, written out once more. This stops compiling if a theorem says something else.
example : ∀ (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {d : Doppio.Bytes.Decoded} {i : X86.Instr},
    conv d = some i → Covers p c d i len := @kraken_covers_rattle
example : ∀ (v : X86.Vendor) (c : X86.CpuModel) (len : Nat) {d : Doppio.Bytes.Decoded} {i : X86.Instr},
    conv d = some i → Covers v.profile c d i len := @kraken_covers_both_manuals
example : ¬ IncIsAddOne := inc_is_not_add_one
example : ¬ SubZeroIsAndSelf := sub_zero_is_not_and_self
example : ∀ c, Differs X86.Vendor.intel.profile c (.instr (.regular .W64 .W32 (.bsr (.low .rax _) (.reg (.low .rbx _)))))
    (.bitOps (.scan .high .b32 .rax (.reg (.low .rbx)))) 3 (krakenOf bsrState).data (krakenOf bsrState).pc bsrState :=
  bsrl_not_covered

open Lean Elab Command in
elab "#audit" : command => do
  let env ← getEnv
  let files := [`Spec, `Wp, `Flags, `Regs, `Basic, `Arith, `Moves, `Shifts, `MulDiv, `Covered, `States, `Differences, `Bytes,
    `FormsImm, `FormsOne, `FormsTwo1, `FormsTwo2, `FormsTwo3, `FormsTwo4, `FormsTwo5, `FormsAddress]
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut lines := #[]
  let mut n := 0
  for f in files do
    let some k := env.getModuleIdx? f | throwError "{f} is not imported"
    for name in env.header.moduleData[k]!.constNames do
      let some info := env.find? name | continue
      if info matches .axiomInfo _ then throwError "{name} is an axiom"
      unless info matches .thmInfo _ do continue
      if name.isInternalDetail then continue
      let axs ← liftCoreM (collectAxioms name)
      let bad := axs.filter (!standard.contains ·)
      unless bad.isEmpty do throwError "{name} rests on {bad}"
      n := n + 1
      lines := lines.push s!"{f}\t{name}\t{", ".intercalate (axs.qsort Name.lt |>.toList.map toString)}"
  for l in lines do IO.println l
  IO.println s!"AUDIT OK: {n} theorems"

#audit

end XForms
