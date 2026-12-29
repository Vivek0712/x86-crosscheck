import Bytes

/-!
# The forms with two registers, part 5 of 5

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem andl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x21] (num a) (num b)) := by
  decode_all a, b

theorem cmovaeq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0x43] (num a) (num b)) := by
  decode_all a, b

theorem cmovel_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0x44] (num a) (num b)) := by
  decode_all a, b

theorem cmpw_r16_r16 (a b : Reg64) :
    BytesCovered (rr .W16 [0x39] (num a) (num b)) := by
  decode_all a, b

theorem imull_imm_r32_r32 :
    (∀ (a b : Reg64) (b0 : Byte), BytesCovered (rr .W32 [0x6b] (num a) (num b) ++ [b0])) ∧
    (∀ (a b : Reg64) (b0 b1 b2 b3 : Byte), BytesCovered (rr .W32 [0x69] (num a) (num b) ++ [b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro a b b0
    decode_imm (fun v => .arithmetic (.imulImm .b32 (gprOf a) (.reg (.low (gprOf b))) v .set)) by immD_immS 1 .W32 [b0] rfl (by decide) (by decide) over a, b
  · intro a b b0 b1 b2 b3
    decode_imm (fun v => .arithmetic (.imulImm .b32 (gprOf a) (.reg (.low (gprOf b))) v .set)) by immD_immS 4 .W32 [b0, b1, b2, b3] rfl (by decide) (by decide) over a, b

theorem imulq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0xaf] (num a) (num b)) := by
  decode_all a, b

theorem movq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x89] (num a) (num b)) := by
  decode_all a, b

theorem sbbq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x19] (num a) (num b)) := by
  decode_all a, b

end XForms
