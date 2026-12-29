import Bytes

/-!
# The forms with two registers, part 3 of 5

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem addq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x01] (num a) (num b)) := by
  decode_all a, b

theorem cmovbl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0x42] (num a) (num b)) := by
  decode_all a, b

theorem cmovneq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0x45] (num a) (num b)) := by
  decode_all a, b

theorem movw_r16_r16 (a b : Reg64) :
    BytesCovered (rr .W16 [0x89] (num a) (num b)) := by
  decode_all a, b

theorem movzwl_r16_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0xb7] (num a) (num b)) := by
  decode_all a, b

theorem orl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x09] (num a) (num b)) := by
  decode_all a, b

theorem testq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x85] (num a) (num b)) := by
  decode_all a, b

theorem xorb_r8_r8 :
    (∀ (a b : Legacy8), BytesCovered ([0x30, modrm a.num b.num])) ∧
    (∀ (a b : Reg64), BytesCovered ([rex8 (num a) (num b), 0x30, modrm (num a) (num b)])) := by
  refine ⟨?_, ?_⟩
  · intro a b
    decode_all a, b
  · intro a b
    decode_all a, b

theorem xorl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x31] (num a) (num b)) := by
  decode_all a, b

end XForms
