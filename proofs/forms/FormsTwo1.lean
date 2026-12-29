import Bytes

/-!
# The forms with two registers, part 1 of 5

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem bsrl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0xbd] (num a) (num b)) := by
  decode_all a, b

theorem cmoval_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0x47] (num a) (num b)) := by
  decode_all a, b

theorem cmoveq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0x44] (num a) (num b)) := by
  decode_all a, b

theorem cmpb_r8_r8 :
    (∀ (a b : Legacy8), BytesCovered ([0x38, modrm a.num b.num])) ∧
    (∀ (a b : Reg64), BytesCovered ([rex8 (num a) (num b), 0x38, modrm (num a) (num b)])) := by
  refine ⟨?_, ?_⟩
  · intro a b
    decode_all a, b
  · intro a b
    decode_all a, b

theorem cmpl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x39] (num a) (num b)) := by
  decode_all a, b

theorem imulq_imm_r64_r64 :
    (∀ (a b : Reg64) (b0 : Byte), BytesCovered (rr .W64 [0x6b] (num a) (num b) ++ [b0])) ∧
    (∀ (a b : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (rr .W64 [0x69] (num a) (num b) ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro a b b0
    decode_imm (fun v => .arithmetic (.imulImm .b64 (gprOf a) (.reg (.low (gprOf b))) v .set)) by immD_immS 1 .W64 [b0] rfl (by decide) (by decide) over a, b
  · intro a b b0 b1 b2 b3
    decode_imm (fun v => .arithmetic (.imulImm .b64 (gprOf a) (.reg (.low (gprOf b))) v .set)) by immD_immS 4 .W64 [b0, b1, b2, b3] rfl (by decide) (by decide) over a, b

theorem subl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x29] (num a) (num b)) := by
  decode_all a, b

theorem testw_r16_r16 (a b : Reg64) :
    BytesCovered (rr .W16 [0x85] (num a) (num b)) := by
  decode_all a, b

end XForms
