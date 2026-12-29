import Bytes

/-!
# The forms with two registers, part 2 of 5

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem addl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x01] (num a) (num b)) := by
  decode_all a, b

theorem andq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x21] (num a) (num b)) := by
  decode_all a, b

theorem bsrq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0xbd] (num a) (num b)) := by
  decode_all a, b

theorem cmovaq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x0f, 0x47] (num a) (num b)) := by
  decode_all a, b

theorem cmovnel_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x0f, 0x45] (num a) (num b)) := by
  decode_all a, b

theorem cmpq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x39] (num a) (num b)) := by
  decode_all a, b

theorem subq_r64_r64 (a b : Reg64) :
    BytesCovered (rr .W64 [0x29] (num a) (num b)) := by
  decode_all a, b

theorem testb_r8_r8 :
    (∀ (a b : Legacy8), BytesCovered ([0x84, modrm a.num b.num])) ∧
    (∀ (a b : Reg64), BytesCovered ([rex8 (num a) (num b), 0x84, modrm (num a) (num b)])) := by
  refine ⟨?_, ?_⟩
  · intro a b
    decode_all a, b
  · intro a b
    decode_all a, b

theorem testl_r32_r32 (a b : Reg64) :
    BytesCovered (rr .W32 [0x85] (num a) (num b)) := by
  decode_all a, b

end XForms
