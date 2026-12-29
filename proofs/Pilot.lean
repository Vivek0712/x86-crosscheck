import X86.Model
import X86.Proofs.Encode.RoundTrip
import X86.Proofs.Instances
import Kraken.X64.OmniSemantics
import DoppioDecode
open Kraken.X64 in
def kAdd : Instr := .regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64))))
def rAdd : X86.Instr := .arithmetic (.alu .add .b64 (.inPlace (.reg (.low .rax) (.reg (.low .rbx)))) .set)
theorem kraken_decodes : Doppio.Bytes.decode [0x48, 0x01, 0xd8] = some (.instr kAdd, 3) := by decide +kernel
theorem rattle_decodes : X86.decodeBytes (X86.Encode.baseline .long64 []) [0x48, 0x01, 0xd8] = some rAdd := by decide +kernel
instance : Kraken.Labels := ⟨fun _ => none⟩
/-- Equal rax and rbx before gives equal rax after, in every outcome Kraken allows. -/
theorem same_rax (c : X86.CpuModel) (r : X86.Regs) (s : Kraken.X64.MachineData) (p : Std.Rco Int64)
    (ha : r.gpr.get .rax = s.regs.rax.toBitVec) (hb : r.gpr.get .rbx = s.regs.rbx.toBitVec) :
    ∃ t, rAdd.dispatch ⟨c, r⟩ { r with rip := r.rip + 3 } = .ret ((), t) ∧
      (kAdd.interp s p (fun d => .done ⟨d, p.upper⟩) (fun t d => .done ⟨d, t⟩)).All
        fun m => m.data.regs.rax.toBitVec = t.gpr.get .rax := by
  have hr : ∃ t, rAdd.dispatch ⟨c, r⟩ { r with rip := r.rip + 3 } = .ret ((), t) ∧
      t.gpr.get .rax = r.gpr.get .rax + r.gpr.get .rbx := ⟨_, rfl, rfl⟩
  obtain ⟨t, h1, h2⟩ := hr
  refine ⟨t, h1, ?_⟩
  rw [h2, ha, hb]
  simp only [kAdd, Kraken.X64.Instr.interp, Kraken.X64.Operation.interp, Kraken.X64.Operand.interp,
    Kraken.X64.RegOrMem.interp, Kraken.X64.Reg.interp, Kraken.X64.MachineData.set, Kraken.X64.MachineData.setReg,
    Kraken.X64.Reg64s.get, Kraken.X64.Reg64s.set, Kraken.X64.Reg64s.get64, Kraken.X64.Reg64s.set64,
    Kraken.Effects.All, Kraken.X64.Width.type, Kraken.X64.Width.bits]
  simp [Kraken.X64.Reg.base, Kraken.X64.Reg.offset, BitVec.take, BitVec.drop, BitVec.replaceLow]
  try (rw [BitVec.add_comm])
  try bv_omega
#print axioms same_rax
#print axioms kraken_decodes
#print axioms rattle_decodes
