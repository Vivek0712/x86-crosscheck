import Bytes

/-!
# The forms with one register, and the jumps

One theorem for each form of `notes/FORMS.tsv`, named after it (`l`, `q`, `w`, `b`: the suffix; operands in the order of
the table, source first). Each says `BytesCovered` for every encoding of the form that occurs in the checker binary, with
any registers and any immediate bytes. `form_encodings.py` checks that no encoding of the binary is missing.
-/

namespace XForms
open X86 (Byte)
open Kraken.X64 (Reg64 Width)

theorem shll_cl_r32 (a : Reg64) :
    BytesCovered (ext .W32 [0xd3] 4 a []) := by
  decode_all a

theorem shlq_cl_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xd3] 4 a []) := by
  decode_all a

theorem shrq_cl_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xd3] 5 a []) := by
  decode_all a

theorem shrl_r32 (a : Reg64) :
    BytesCovered (ext .W32 [0xd1] 5 a []) := by
  decode_all a

theorem shrq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xd1] 5 a []) := by
  decode_all a

theorem decq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xff] 1 a []) := by
  decode_all a

theorem incq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xff] 0 a []) := by
  decode_all a

theorem divl_r32 (a : Reg64) :
    BytesCovered (ext .W32 [0xf7] 6 a []) := by
  decode_all a

theorem divq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xf7] 6 a []) := by
  decode_all a

theorem mulq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xf7] 4 a []) := by
  decode_all a

theorem negl_r32 (a : Reg64) :
    BytesCovered (ext .W32 [0xf7] 3 a []) := by
  decode_all a

theorem negq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xf7] 3 a []) := by
  decode_all a

theorem notl_r32 (a : Reg64) :
    BytesCovered (ext .W32 [0xf7] 2 a []) := by
  decode_all a

theorem notq_r64 (a : Reg64) :
    BytesCovered (ext .W64 [0xf7] 2 a []) := by
  decode_all a

theorem bswapl_r32 (a : Reg64) :
    BytesCovered (rex .W32 0 (num a) ++ [0x0f, BitVec.ofNat 8 (0xc8 + num a % 8)]) := by
  decode_all a

theorem bswapq_r64 (a : Reg64) :
    BytesCovered (rex .W64 0 (num a) ++ [0x0f, BitVec.ofNat 8 (0xc8 + num a % 8)]) := by
  decode_all a

theorem setb_r8 :
    (∀ (a : Legacy8), BytesCovered ([0x0f, 0x92, modrm 0 a.num])) ∧
    (∀ (a : Reg64), BytesCovered ([rex8 0 (num a), 0x0f, 0x92, modrm 0 (num a)])) := by
  refine ⟨?_, ?_⟩
  · intro a
    decode_all a
  · intro a
    decode_all a

theorem sete_r8 :
    (∀ (a : Legacy8), BytesCovered ([0x0f, 0x94, modrm 0 a.num])) ∧
    (∀ (a : Reg64), BytesCovered ([rex8 0 (num a), 0x0f, 0x94, modrm 0 (num a)])) := by
  refine ⟨?_, ?_⟩
  · intro a
    decode_all a
  · intro a
    decode_all a

theorem setne_r8 :
    (∀ (a : Legacy8), BytesCovered ([0x0f, 0x95, modrm 0 a.num])) ∧
    (∀ (a : Reg64), BytesCovered ([rex8 0 (num a), 0x0f, 0x95, modrm 0 (num a)])) := by
  refine ⟨?_, ?_⟩
  · intro a
    decode_all a
  · intro a
    decode_all a

theorem ja_label :
    (∀ (b0 : Byte), BytesCovered ([0x77, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x87, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .above .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .above .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jae_label :
    (∀ (b0 : Byte), BytesCovered ([0x73, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x83, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .aboveOrEqual .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .aboveOrEqual .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jb_label :
    (∀ (b0 : Byte), BytesCovered ([0x72, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x82, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .below .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .below .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jbe_label :
    (∀ (b0 : Byte), BytesCovered ([0x76, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x86, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .belowOrEqual .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .belowOrEqual .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem je_label :
    (∀ (b0 : Byte), BytesCovered ([0x74, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x84, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .equal .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .equal .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jg_label :
    (∀ (b0 : Byte), BytesCovered ([0x7f, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x8f, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .greater .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .greater .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jge_label :
    (∀ (b0 : Byte), BytesCovered ([0x7d, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x8d, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .greaterOrEqual .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .greaterOrEqual .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jl_label :
    (∀ (b0 : Byte), BytesCovered ([0x7c, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x8c, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .less .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .less .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jle_label :
    (∀ (b0 : Byte), BytesCovered ([0x7e, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x8e, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .lessOrEqual .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .lessOrEqual .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jne_label :
    (∀ (b0 : Byte), BytesCovered ([0x75, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x85, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .notEqual .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .notEqual .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jns_label :
    (∀ (b0 : Byte), BytesCovered ([0x79, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x89, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .nonNegative .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .nonNegative .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem js_label :
    (∀ (b0 : Byte), BytesCovered ([0x78, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0x0f, 0x88, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jcc .negative .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jcc .negative .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

theorem jmp_label :
    (∀ (b0 : Byte), BytesCovered ([0xeb, b0])) ∧
    (∀ (b0 b1 b2 b3 : Byte), BytesCovered ([0xe9, b0, b1, b2, b3])) := by
  refine ⟨?_, ?_⟩
  · intro b0
    decode_imm (fun v => .branch (.jmp .b64 v)) by relD_relS 1 [b0] rfl (by decide) over
  · intro b0 b1 b2 b3
    decode_imm (fun v => .branch (.jmp .b64 v)) by relD_relS 4 [b0, b1, b2, b3] rfl (by decide) over

end XForms
