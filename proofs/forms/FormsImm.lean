import Bytes

/-!
# The forms with an immediate

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem addl_imm_r32 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W32 [0x83] 0 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0x81] 0 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W32 ++ rex .W32 0 0 ++ [0x05] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b32 0 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b32 0 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b32 0 (.low .rax) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem addq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 0 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 0 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x05] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 0 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 0 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 0 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem addw_imm_r16 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W16 [0x83] 0 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 : Byte), BytesCovered (ext .W16 [0x81] 0 a [b0, b1])) ∧
    (∀ (b0 b1 : Byte), BytesCovered (pre .W16 ++ rex .W16 0 0 ++ [0x05] ++ [b0, b1])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b16 0 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W16 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1
    decode_imm (fun v => alu .b16 0 (.low (gprOf a)) (.imm v)) by immD_immS 2 .W16 [b0, b1] rfl (by decide) (by decide) over a
  · intro b0 b1
    decode_imm (fun v => alu .b16 0 (.low .rax) (.imm v)) by immD_immS 2 .W16 [b0, b1] rfl (by decide) (by decide) over

theorem adcq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 2 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 2 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x15] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 2 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 2 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 2 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem andl_imm_r32 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W32 [0x83] 4 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0x81] 4 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W32 ++ rex .W32 0 0 ++ [0x25] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b32 4 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b32 4 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b32 4 (.low .rax) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem andq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 4 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 4 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x25] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 4 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 4 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 4 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem orl_imm_r32 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W32 [0x83] 1 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0x81] 1 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W32 ++ rex .W32 0 0 ++ [0x0d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b32 1 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b32 1 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b32 1 (.low .rax) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem orq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 1 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 1 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x0d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 1 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 1 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 1 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem sbbq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 3 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 3 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x1d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 3 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 3 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 3 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem subl_imm_r32 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W32 [0x83] 5 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0x81] 5 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W32 ++ rex .W32 0 0 ++ [0x2d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b32 5 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b32 5 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b32 5 (.low .rax) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem subq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 5 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 5 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x2d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 5 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 5 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 5 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem xorl_imm_r32 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W32 [0x83] 6 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0x81] 6 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W32 ++ rex .W32 0 0 ++ [0x35] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b32 6 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b32 6 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b32 6 (.low .rax) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem xorq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 6 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 6 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x35] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 6 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 6 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 6 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem cmpw_imm_r16 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W16 [0x83] 7 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 : Byte), BytesCovered (ext .W16 [0x81] 7 a [b0, b1])) ∧
    (∀ (b0 b1 : Byte), BytesCovered (pre .W16 ++ rex .W16 0 0 ++ [0x3d] ++ [b0, b1])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b16 7 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W16 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1
    decode_imm (fun v => alu .b16 7 (.low (gprOf a)) (.imm v)) by immD_immS 2 .W16 [b0, b1] rfl (by decide) (by decide) over a
  · intro b0 b1
    decode_imm (fun v => alu .b16 7 (.low .rax) (.imm v)) by immD_immS 2 .W16 [b0, b1] rfl (by decide) (by decide) over

theorem cmpl_imm_r32 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W32 [0x83] 7 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0x81] 7 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W32 ++ rex .W32 0 0 ++ [0x3d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b32 7 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b32 7 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b32 7 (.low .rax) (.imm v)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem cmpq_imm_r64 :
    (∀ (a : Reg64) (b0 : Byte), BytesCovered (ext .W64 [0x83] 7 a [b0])) ∧
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0x81] 7 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (pre .W64 ++ rex .W64 0 0 ++ [0x3d] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b64 7 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a
  · intro a b0 b1 b2 b3
    decode_imm (fun v => alu .b64 7 (.low (gprOf a)) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => alu .b64 7 (.low .rax) (.imm v)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem cmpb_imm_r8 :
    (∀ (a : Legacy8) (b0 : Byte), BytesCovered ([0x80, modrm 7 a.num, b0])) ∧
    (∀ (a : Reg64) (b0 : Byte), BytesCovered ([rex8 0 (num a), 0x80, modrm 7 (num a), b0])) ∧
    (∀ (b0 : Byte), BytesCovered ([0x3c, b0])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => alu .b8 7 a.reg (.imm v)) by immD_immS 1 .W8 [b0] rfl (by decide) (by decide) over a
  · intro a b0
    decode_imm (fun v => alu .b8 7 (.low (gprOf a)) (.imm v)) by immD_immS 1 .W8 [b0] rfl (by decide) (by decide) over a
  · intro b0
    decode_imm (fun v => alu .b8 7 (.low .rax) (.imm v)) by immD_immS 1 .W8 [b0] rfl (by decide) (by decide) over

theorem testb_imm_r8 :
    (∀ (a : Legacy8) (b0 : Byte), BytesCovered ([0xf6, modrm 0 a.num, b0])) ∧
    (∀ (a : Reg64) (b0 : Byte), BytesCovered ([rex8 0 (num a), 0xf6, modrm 0 (num a), b0])) ∧
    (∀ (b0 : Byte), BytesCovered ([0xa8, b0])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b0
    decode_imm (fun v => .arithmetic (.test .b8 (.reg a.reg) (.imm v))) by immD_immS 1 .W8 [b0] rfl (by decide) (by decide) over a
  · intro a b0
    decode_imm (fun v => .arithmetic (.test .b8 (.reg (.low (gprOf a))) (.imm v))) by immD_immS 1 .W8 [b0] rfl (by decide) (by decide) over a
  · intro b0
    decode_imm (fun v => .arithmetic (.test .b8 (.reg (.low .rax)) (.imm v))) by immD_immS 1 .W8 [b0] rfl (by decide) (by decide) over

theorem testl_imm_r32 :
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W32 [0xf7] 0 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (rex .W32 0 0 ++ [0xa9] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro a b0 b1 b2 b3
    decode_imm (fun v => .arithmetic (.test .b32 (.reg (.low (gprOf a))) (.imm v))) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => .arithmetic (.test .b32 (.reg (.low .rax)) (.imm v))) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem testq_imm_r64 :
    (∀ (a : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (ext .W64 [0xf7] 0 a [b0, b1, b2, b3])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered (rex .W64 0 0 ++ [0xa9] ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro a b0 b1 b2 b3
    decode_imm (fun v => .arithmetic (.test .b64 (.reg (.low (gprOf a))) (.imm v))) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a
  · intro b0 b1 b2 b3
    decode_imm (fun v => .arithmetic (.test .b64 (.reg (.low .rax)) (.imm v))) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over

theorem movl_imm_r32 (a : Reg64) (b0 b1 b2 b3 : Byte) :
    BytesCovered (rex .W32 0 (num a) ++ [BitVec.ofNat 8 (0xb8 + num a % 8)] ++ [b0, b1, b2, b3]) := by
  decode_imm (fun v => .move (.mov .b32 (.reg (.low (gprOf a)) (.imm v)))) by immD_immU 4 .W32 [b0, b1, b2, b3] rfl rfl over a

theorem movq_imm_r64 (a : Reg64) (b0 b1 b2 b3 : Byte) :
    BytesCovered (ext .W64 [0xc7] 0 a [b0, b1, b2, b3]) := by
  decode_imm (fun v => .move (.mov .b64 (.reg (.low (gprOf a)) (.imm v)))) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a

theorem movabsq_imm64_r64 (a : Reg64) (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    BytesCovered (rex .W64 0 (num a) ++ [BitVec.ofNat 8 (0xb8 + num a % 8)] ++ [b0, b1, b2, b3, b4, b5, b6, b7]) := by
  decode_imm (fun v => .move (.mov .b64 (.reg (.low (gprOf a)) (.imm v)))) by immD_immU 8 .W64 [b0, b1, b2, b3, b4, b5, b6, b7] rfl rfl over a

theorem shll_imm_r32 (a : Reg64) (b0 : Byte) :
    BytesCovered (ext .W32 [0xc1] 4 a [b0]) := by
  decode_imm (fun v => .shift (.shift .shl .b32 (.inPlace (.reg (.low (gprOf a)))) (.imm v) .set)) by immD_immU 1 .W8 [b0] rfl rfl over a

theorem shlq_imm_r64 (a : Reg64) (b0 : Byte) :
    BytesCovered (ext .W64 [0xc1] 4 a [b0]) := by
  decode_imm (fun v => .shift (.shift .shl .b64 (.inPlace (.reg (.low (gprOf a)))) (.imm v) .set)) by immD_immU 1 .W8 [b0] rfl rfl over a

theorem shrl_imm_r32 (a : Reg64) (b0 : Byte) :
    BytesCovered (ext .W32 [0xc1] 5 a [b0]) := by
  decode_imm (fun v => .shift (.shift .shr .b32 (.inPlace (.reg (.low (gprOf a)))) (.imm v) .set)) by immD_immU 1 .W8 [b0] rfl rfl over a

theorem shrq_imm_r64 (a : Reg64) (b0 : Byte) :
    BytesCovered (ext .W64 [0xc1] 5 a [b0]) := by
  decode_imm (fun v => .shift (.shift .shr .b64 (.inPlace (.reg (.low (gprOf a)))) (.imm v) .set)) by immD_immU 1 .W8 [b0] rfl rfl over a

theorem sarq_imm_r64 (a : Reg64) (b0 : Byte) :
    BytesCovered (ext .W64 [0xc1] 7 a [b0]) := by
  decode_imm (fun v => .shift (.shift .sar .b64 (.inPlace (.reg (.low (gprOf a)))) (.imm v) .set)) by immD_immU 1 .W8 [b0] rfl rfl over a

end XForms
