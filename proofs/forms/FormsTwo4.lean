import Bytes

/-!
# The forms with two registers, part 4 of 5

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem adcq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x11] (num a) (num b)) := by
  decode_all a, b

theorem cmovael_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0x43] (num a) (num b)) := by
  decode_all a, b

theorem cmovbq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0x42] (num a) (num b)) := by
  decode_all a, b

theorem movl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x89] (num a) (num b)) := by
  decode_all a, b

theorem movzbl_r8_r32 :
    (∀ (a b : Legacy8), BytesCovered ([0x0f, 0xb6, modrm a.num b.num])) ∧
    (∀ (a b : Reg64), BytesCovered ([rex8 (num a) (num b), 0x0f, 0xb6, modrm (num a) (num b)])) := by
  refine ⟨?_, ?_⟩
  · intro a b
    decode_all a, b
  · intro a b
    decode_all a, b

theorem orq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x09] (num a) (num b)) := by
  decode_all a, b

theorem xchgq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x87] (num a) (num b)) := by
  decode_all a, b

theorem xorq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x31] (num a) (num b)) := by
  decode_all a, b

end XForms
