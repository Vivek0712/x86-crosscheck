import Bytes

/-!
# lea and prefetch: every encoding of the binary

Written by `form_encodings.py --write-address`. These forms have an address, but no access to memory. The theorems
`cover_lea` and `cover_prefetch` hold for any registers, scale and distance, from the decoded instruction. Here both
decoders are run on each choice of registers and scale that occurs in the checker binary, for ANY distance. Choices
that do not occur are not here.
-/

namespace XForms
open X86 (Byte)

theorem leal_m32_r32_shape0 (b0 : Byte) : BytesCovered [0x41, 0x8d, 0x42, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape1 (b0 : Byte) : BytesCovered [0x41, 0x8d, 0x48, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rcx ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape2 (b0 : Byte) : BytesCovered [0x41, 0x8d, 0x72, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rsi ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape3 (b0 b1 b2 b3 : Byte) : BytesCovered [0x42, 0x8d, 0x94, 0x22, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.r12, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leal_m32_r32_shape4 : BytesCovered [0x43, 0x8d, 0x04, 0x1b] := by
  decode_all
theorem leal_m32_r32_shape5 : BytesCovered [0x43, 0x8d, 0x2c, 0xa4] := by
  decode_all
theorem leal_m32_r32_shape6 (b0 : Byte) : BytesCovered [0x44, 0x8d, 0x41, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r8 ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape7 (b0 : Byte) : BytesCovered [0x44, 0x8d, 0x53, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r10 ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape8 (b0 : Byte) : BytesCovered [0x44, 0x8d, 0x5e, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r11 ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape9 (b0 : Byte) : BytesCovered [0x45, 0x8d, 0x41, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r8 ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape10 (b0 : Byte) : BytesCovered [0x45, 0x8d, 0x45, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r8 ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape11 (b0 : Byte) : BytesCovered [0x45, 0x8d, 0x48, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r9 ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape12 (b0 : Byte) : BytesCovered [0x45, 0x8d, 0x5a, b0] := by
  decode_imm (fun v => .move (.lea .b32 .r11 ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape13 (b0 b1 b2 b3 : Byte) : BytesCovered [0x45, 0x8d, 0x9a, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .r11 ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leal_m32_r32_shape14 : BytesCovered [0x46, 0x8d, 0x04, 0x00] := by
  decode_all
theorem leal_m32_r32_shape15 : BytesCovered [0x8d, 0x0c, 0x00] := by
  decode_all
theorem leal_m32_r32_shape16 : BytesCovered [0x8d, 0x0c, 0x12] := by
  decode_all
theorem leal_m32_r32_shape17 : BytesCovered [0x8d, 0x0c, 0x3f] := by
  decode_all
theorem leal_m32_r32_shape18 : BytesCovered [0x8d, 0x14, 0x08] := by
  decode_all
theorem leal_m32_r32_shape19 (b0 : Byte) : BytesCovered [0x8d, 0x41, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape20 (b0 : Byte) : BytesCovered [0x8d, 0x43, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape21 (b0 : Byte) : BytesCovered [0x8d, 0x44, 0x2d, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ss, (.regs (some .rbp) (some ⟨.rbp, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape22 (b0 : Byte) : BytesCovered [0x8d, 0x44, 0x41, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ds, (.regs (some .rcx) (some ⟨.rax, .x2⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape23 (b0 : Byte) : BytesCovered [0x8d, 0x45, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape24 (b0 : Byte) : BytesCovered [0x8d, 0x48, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rcx ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape25 (b0 : Byte) : BytesCovered [0x8d, 0x4c, 0x09, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rcx ⟨.ds, (.regs (some .rcx) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape26 (b0 : Byte) : BytesCovered [0x8d, 0x4c, 0x31, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rcx ⟨.ds, (.regs (some .rcx) (some ⟨.rsi, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape27 (b0 : Byte) : BytesCovered [0x8d, 0x4c, 0x39, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rcx ⟨.ds, (.regs (some .rcx) (some ⟨.rdi, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape28 (b0 : Byte) : BytesCovered [0x8d, 0x50, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape29 (b0 : Byte) : BytesCovered [0x8d, 0x51, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape30 (b0 : Byte) : BytesCovered [0x8d, 0x52, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape31 (b0 : Byte) : BytesCovered [0x8d, 0x53, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape32 (b0 : Byte) : BytesCovered [0x8d, 0x54, 0x32, b0] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.rsi, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leal_m32_r32_shape33 (b0 b1 b2 b3 : Byte) : BytesCovered [0x8d, 0x86, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .rax ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leal_m32_r32_shape34 (b0 b1 b2 b3 : Byte) : BytesCovered [0x8d, 0x90, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .rdx ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leal_m32_r32_shape35 (b0 b1 b2 b3 : Byte) : BytesCovered [0x8d, 0xb1, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .rsi ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leal_m32_r32_shape36 (b0 b1 b2 b3 : Byte) : BytesCovered [0x8d, 0xb4, 0x06, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .rsi ⟨.ds, (.regs (some .rsi) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leal_m32_r32_shape37 (b0 b1 b2 b3 : Byte) : BytesCovered [0x8d, 0xbc, 0x07, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b32 .rdi ⟨.ds, (.regs (some .rdi) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over

def leal_m32_r32_0 : List (List Byte) := [
  [0x41, 0x8d, 0x42, 0x01],
  [0x41, 0x8d, 0x48, 0x0f],
  [0x41, 0x8d, 0x72, 0x08],
  [0x42, 0x8d, 0x94, 0x22, 0x02, 0x00, 0xff, 0xff],
  [0x43, 0x8d, 0x04, 0x1b],
  [0x43, 0x8d, 0x2c, 0xa4],
  [0x44, 0x8d, 0x41, 0x01],
  [0x44, 0x8d, 0x53, 0x01],
  [0x44, 0x8d, 0x5e, 0x03],
  [0x45, 0x8d, 0x41, 0x01],
  [0x45, 0x8d, 0x45, 0xff],
  [0x45, 0x8d, 0x48, 0xff],
  [0x45, 0x8d, 0x5a, 0x0a],
  [0x45, 0x8d, 0x9a, 0x00, 0x00, 0xff, 0xff],
  [0x46, 0x8d, 0x04, 0x00],
  [0x8d, 0x0c, 0x00],
  [0x8d, 0x0c, 0x12],
  [0x8d, 0x0c, 0x3f],
  [0x8d, 0x14, 0x08],
  [0x8d, 0x41, 0xff],
  [0x8d, 0x43, 0x01],
  [0x8d, 0x44, 0x2d, 0x00],
  [0x8d, 0x44, 0x41, 0x01],
  [0x8d, 0x45, 0x01],
  [0x8d, 0x48, 0x01],
  [0x8d, 0x48, 0x02],
  [0x8d, 0x4c, 0x09, 0x02],
  [0x8d, 0x4c, 0x31, 0x05],
  [0x8d, 0x4c, 0x39, 0x05],
  [0x8d, 0x4c, 0x39, 0x06],
  [0x8d, 0x4c, 0x39, 0x07],
  [0x8d, 0x50, 0x01],
  [0x8d, 0x51, 0x01],
  [0x8d, 0x52, 0x03],
  [0x8d, 0x53, 0x01],
  [0x8d, 0x54, 0x32, 0x05],
  [0x8d, 0x86, 0x00, 0x00, 0xff, 0xff],
  [0x8d, 0x90, 0x76, 0x76, 0x76, 0x76],
  [0x8d, 0xb1, 0x00, 0x01, 0x00, 0x00],
  [0x8d, 0xb4, 0x06, 0x00, 0xe1, 0xf5, 0x05],
  [0x8d, 0xbc, 0x07, 0x00, 0xe1, 0xf5, 0x05]]

theorem leal_m32_r32_0_covered : ∀ bs ∈ leal_m32_r32_0, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape0 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape1 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape2 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape3 0x02 0x00 0xff 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape4, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape5, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape6 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape7 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape8 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape9 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape10 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape11 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape12 0x0a, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape13 0x00 0x00 0xff 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape14, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape15, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape16, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape17, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape18, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape19 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape20 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape21 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape22 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape23 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape24 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape24 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape25 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape26 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape27 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape27 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape27 0x07, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape28 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape29 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape30 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape31 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape32 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape33 0x00 0x00 0xff 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape34 0x76 0x76 0x76 0x76, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape35 0x00 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape36 0x00 0xe1 0xf5 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leal_m32_r32_shape37 0x00 0xe1 0xf5 0x05, ?_⟩
  exact fun _ h => nomatch h

/-- The 41 encodings of the binary, in 38 choices of registers and scale. -/
def leal_m32_r32_encodings : List (List Byte) := leal_m32_r32_0

theorem leal_m32_r32 : ∀ bs ∈ leal_m32_r32_encodings, BytesCovered bs := by
  intro bs h
  exact leal_m32_r32_0_covered bs h

theorem leaq_m64_r64_shape0 : BytesCovered [0x48, 0x8d, 0x04, 0x0e] := by
  decode_all
theorem leaq_m64_r64_shape1 : BytesCovered [0x48, 0x8d, 0x04, 0x0f] := by
  decode_all
theorem leaq_m64_r64_shape2 : BytesCovered [0x48, 0x8d, 0x04, 0x36] := by
  decode_all
theorem leaq_m64_r64_shape3 : BytesCovered [0x48, 0x8d, 0x04, 0x37] := by
  decode_all
theorem leaq_m64_r64_shape4 : BytesCovered [0x48, 0x8d, 0x04, 0x38] := by
  decode_all
theorem leaq_m64_r64_shape5 : BytesCovered [0x48, 0x8d, 0x04, 0x41] := by
  decode_all
theorem leaq_m64_r64_shape6 : BytesCovered [0x48, 0x8d, 0x04, 0x42] := by
  decode_all
theorem leaq_m64_r64_shape7 : BytesCovered [0x48, 0x8d, 0x04, 0x48] := by
  decode_all
theorem leaq_m64_r64_shape8 : BytesCovered [0x48, 0x8d, 0x04, 0x4e] := by
  decode_all
theorem leaq_m64_r64_shape9 : BytesCovered [0x48, 0x8d, 0x04, 0x80] := by
  decode_all
theorem leaq_m64_r64_shape10 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x04, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs none (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape11 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x04, 0x95, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs none (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape12 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x04, 0xbd, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs none (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape13 : BytesCovered [0x48, 0x8d, 0x04, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape14 : BytesCovered [0x48, 0x8d, 0x04, 0xc2] := by
  decode_all
theorem leaq_m64_r64_shape15 : BytesCovered [0x48, 0x8d, 0x04, 0xc6] := by
  decode_all
theorem leaq_m64_r64_shape16 : BytesCovered [0x48, 0x8d, 0x04, 0xc8] := by
  decode_all
theorem leaq_m64_r64_shape17 : BytesCovered [0x48, 0x8d, 0x04, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape18 : BytesCovered [0x48, 0x8d, 0x04, 0xd0] := by
  decode_all
theorem leaq_m64_r64_shape19 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x04, 0xd5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs none (some ⟨.rdx, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape20 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x04, 0xf5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs none (some ⟨.rsi, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape21 : BytesCovered [0x48, 0x8d, 0x04, 0xf8] := by
  decode_all
theorem leaq_m64_r64_shape22 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x05, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape23 : BytesCovered [0x48, 0x8d, 0x0c, 0x1a] := by
  decode_all
theorem leaq_m64_r64_shape24 : BytesCovered [0x48, 0x8d, 0x0c, 0x1f] := by
  decode_all
theorem leaq_m64_r64_shape25 : BytesCovered [0x48, 0x8d, 0x0c, 0x32] := by
  decode_all
theorem leaq_m64_r64_shape26 : BytesCovered [0x48, 0x8d, 0x0c, 0x4a] := by
  decode_all
theorem leaq_m64_r64_shape27 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0x4d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rcx, .x2⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape28 : BytesCovered [0x48, 0x8d, 0x0c, 0x56] := by
  decode_all
theorem leaq_m64_r64_shape29 : BytesCovered [0x48, 0x8d, 0x0c, 0x7a] := by
  decode_all
theorem leaq_m64_r64_shape30 : BytesCovered [0x48, 0x8d, 0x0c, 0x81] := by
  decode_all
theorem leaq_m64_r64_shape31 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape32 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0x8d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape33 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0xad, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rbp, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape34 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0xb5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rsi, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape35 : BytesCovered [0x48, 0x8d, 0x0c, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape36 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0xc5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape37 : BytesCovered [0x48, 0x8d, 0x0c, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape38 : BytesCovered [0x48, 0x8d, 0x0c, 0xd0] := by
  decode_all
theorem leaq_m64_r64_shape39 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0c, 0xd5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.rdx, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape40 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x0d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape41 : BytesCovered [0x48, 0x8d, 0x14, 0x0f] := by
  decode_all
theorem leaq_m64_r64_shape42 : BytesCovered [0x48, 0x8d, 0x14, 0x2f] := by
  decode_all
theorem leaq_m64_r64_shape43 : BytesCovered [0x48, 0x8d, 0x14, 0x49] := by
  decode_all
theorem leaq_m64_r64_shape44 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x14, 0x4d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs none (some ⟨.rcx, .x2⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape45 : BytesCovered [0x48, 0x8d, 0x14, 0x8a] := by
  decode_all
theorem leaq_m64_r64_shape46 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x14, 0x9d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs none (some ⟨.rbx, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape47 : BytesCovered [0x48, 0x8d, 0x14, 0xaa] := by
  decode_all
theorem leaq_m64_r64_shape48 : BytesCovered [0x48, 0x8d, 0x14, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape49 : BytesCovered [0x48, 0x8d, 0x14, 0xc2] := by
  decode_all
theorem leaq_m64_r64_shape50 : BytesCovered [0x48, 0x8d, 0x14, 0xd1] := by
  decode_all
theorem leaq_m64_r64_shape51 : BytesCovered [0x48, 0x8d, 0x14, 0xd6] := by
  decode_all
theorem leaq_m64_r64_shape52 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x14, 0xf5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs none (some ⟨.rsi, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape53 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x15, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape54 : BytesCovered [0x48, 0x8d, 0x1c, 0x8e] := by
  decode_all
theorem leaq_m64_r64_shape55 : BytesCovered [0x48, 0x8d, 0x1c, 0xc8] := by
  decode_all
theorem leaq_m64_r64_shape56 : BytesCovered [0x48, 0x8d, 0x1c, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape57 : BytesCovered [0x48, 0x8d, 0x1c, 0xcb] := by
  decode_all
theorem leaq_m64_r64_shape58 : BytesCovered [0x48, 0x8d, 0x1c, 0xf8] := by
  decode_all
theorem leaq_m64_r64_shape59 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x1d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape60 : BytesCovered [0x48, 0x8d, 0x2c, 0x37] := by
  decode_all
theorem leaq_m64_r64_shape61 : BytesCovered [0x48, 0x8d, 0x2c, 0x39] := by
  decode_all
theorem leaq_m64_r64_shape62 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x2c, 0xad, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs none (some ⟨.rbp, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape63 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x2d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape64 : BytesCovered [0x48, 0x8d, 0x34, 0x08] := by
  decode_all
theorem leaq_m64_r64_shape65 : BytesCovered [0x48, 0x8d, 0x34, 0x84] := by
  decode_all
theorem leaq_m64_r64_shape66 : BytesCovered [0x48, 0x8d, 0x34, 0x86] := by
  decode_all
theorem leaq_m64_r64_shape67 : BytesCovered [0x48, 0x8d, 0x34, 0x94] := by
  decode_all
theorem leaq_m64_r64_shape68 : BytesCovered [0x48, 0x8d, 0x34, 0x96] := by
  decode_all
theorem leaq_m64_r64_shape69 : BytesCovered [0x48, 0x8d, 0x34, 0xc6] := by
  decode_all
theorem leaq_m64_r64_shape70 : BytesCovered [0x48, 0x8d, 0x34, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape71 : BytesCovered [0x48, 0x8d, 0x34, 0xf0] := by
  decode_all
theorem leaq_m64_r64_shape72 : BytesCovered [0x48, 0x8d, 0x34, 0xf1] := by
  decode_all
theorem leaq_m64_r64_shape73 : BytesCovered [0x48, 0x8d, 0x34, 0xf2] := by
  decode_all
theorem leaq_m64_r64_shape74 : BytesCovered [0x48, 0x8d, 0x34, 0xf7] := by
  decode_all
theorem leaq_m64_r64_shape75 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x35, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape76 : BytesCovered [0x48, 0x8d, 0x3c, 0x24] := by
  decode_all
theorem leaq_m64_r64_shape77 : BytesCovered [0x48, 0x8d, 0x3c, 0x33] := by
  decode_all
theorem leaq_m64_r64_shape78 : BytesCovered [0x48, 0x8d, 0x3c, 0x40] := by
  decode_all
theorem leaq_m64_r64_shape79 : BytesCovered [0x48, 0x8d, 0x3c, 0x76] := by
  decode_all
theorem leaq_m64_r64_shape80 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape81 : BytesCovered [0x48, 0x8d, 0x3c, 0x87] := by
  decode_all
theorem leaq_m64_r64_shape82 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0x8d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape83 : BytesCovered [0x48, 0x8d, 0x3c, 0x8f] := by
  decode_all
theorem leaq_m64_r64_shape84 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0xad, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rbp, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape85 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0xb5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rsi, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape86 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0xbd, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape87 : BytesCovered [0x48, 0x8d, 0x3c, 0xc7] := by
  decode_all
theorem leaq_m64_r64_shape88 : BytesCovered [0x48, 0x8d, 0x3c, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape89 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0xdd, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rbx, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape90 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0xed, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rbp, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape91 : BytesCovered [0x48, 0x8d, 0x3c, 0xf2] := by
  decode_all
theorem leaq_m64_r64_shape92 : BytesCovered [0x48, 0x8d, 0x3c, 0xfa] := by
  decode_all
theorem leaq_m64_r64_shape93 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3c, 0xfd, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.rdi, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape94 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x3d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape95 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x40, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape96 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x41, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape97 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x42, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape98 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x43, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape99 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x00, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rax) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape100 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x05, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape101 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x08, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rax) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape102 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x16, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rsi) (some ⟨.rdx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape103 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape104 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x2b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rbx) (some ⟨.rbp, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape105 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0x90, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rax) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape106 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x44, 0xc1, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rcx) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape107 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x45, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape108 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x46, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape109 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x47, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rdi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape110 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x48, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape111 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x49, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape112 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape113 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape114 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4c, 0x0b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rbx) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape115 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4c, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape116 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4c, 0x8d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ss, (.regs (some .rbp) (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape117 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4c, 0x91, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rcx) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape118 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4c, 0xc1, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rcx) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape119 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape120 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape121 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x4f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rdi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape122 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x50, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape123 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x51, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape124 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x53, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape125 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x54, 0x02, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape126 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x54, 0x0a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape127 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x54, 0x10, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rax) (some ⟨.rdx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape128 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x54, 0x13, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rbx) (some ⟨.rdx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape129 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x54, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape130 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x54, 0xf2, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.rsi, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape131 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x55, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape132 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x56, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape133 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x57, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape134 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x5a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape135 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x5c, 0x03, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rbx) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape136 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x5c, 0x83, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rbx) (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape137 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x5e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape138 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x5f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rdi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape139 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x65, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsp ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape140 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x68, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape141 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x6c, 0x08, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs (some .rax) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape142 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x6c, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape143 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x6c, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape144 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x6c, 0xcd, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ss, (.regs (some .rbp) (some ⟨.rcx, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape145 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x6d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape146 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x6e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape147 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x70, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape148 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x71, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape149 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x72, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape150 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x73, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape151 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0x05, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape152 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0x1e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rsi) (some ⟨.rbx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape153 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape154 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0x36, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rsi) (some ⟨.rsi, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape155 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0x95, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rbp) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape156 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0xac, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rsp) (some ⟨.rbp, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape157 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x74, 0xf5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rbp) (some ⟨.rsi, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape158 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x75, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape159 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x76, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape160 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x78, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape161 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x79, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape162 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape163 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape164 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0x05, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape165 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0x16, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rsi) (some ⟨.rdx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape166 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape167 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0x6d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ss, (.regs (some .rbp) (some ⟨.rbp, .x2⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape168 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape169 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0xca, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rdx) (some ⟨.rcx, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape170 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7c, 0xfd, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ss, (.regs (some .rbp) (some ⟨.rdi, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape171 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape172 (b0 : Byte) : BytesCovered [0x48, 0x8d, 0x7e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape173 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x84, 0x05, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape174 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x84, 0x24, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape175 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape176 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x88, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape177 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x89, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape178 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x8c, 0x0d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ss, (.regs (some .rbp) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape179 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x8c, 0x24, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape180 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x8d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape181 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0x94, 0x32, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.rsi, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape182 (b0 b1 b2 b3 : Byte) : BytesCovered [0x48, 0x8d, 0xa5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rsp ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape183 : BytesCovered [0x49, 0x8d, 0x04, 0x2c] := by
  decode_all
theorem leaq_m64_r64_shape184 : BytesCovered [0x49, 0x8d, 0x04, 0x38] := by
  decode_all
theorem leaq_m64_r64_shape185 : BytesCovered [0x49, 0x8d, 0x04, 0xc0] := by
  decode_all
theorem leaq_m64_r64_shape186 : BytesCovered [0x49, 0x8d, 0x04, 0xc2] := by
  decode_all
theorem leaq_m64_r64_shape187 : BytesCovered [0x49, 0x8d, 0x04, 0xc3] := by
  decode_all
theorem leaq_m64_r64_shape188 : BytesCovered [0x49, 0x8d, 0x0c, 0x01] := by
  decode_all
theorem leaq_m64_r64_shape189 : BytesCovered [0x49, 0x8d, 0x0c, 0xaf] := by
  decode_all
theorem leaq_m64_r64_shape190 : BytesCovered [0x49, 0x8d, 0x14, 0x4b] := by
  decode_all
theorem leaq_m64_r64_shape191 : BytesCovered [0x49, 0x8d, 0x14, 0x87] := by
  decode_all
theorem leaq_m64_r64_shape192 : BytesCovered [0x49, 0x8d, 0x14, 0xaf] := by
  decode_all
theorem leaq_m64_r64_shape193 : BytesCovered [0x49, 0x8d, 0x14, 0xd1] := by
  decode_all
theorem leaq_m64_r64_shape194 : BytesCovered [0x49, 0x8d, 0x2c, 0xc0] := by
  decode_all
theorem leaq_m64_r64_shape195 : BytesCovered [0x49, 0x8d, 0x34, 0x87] := by
  decode_all
theorem leaq_m64_r64_shape196 : BytesCovered [0x49, 0x8d, 0x34, 0xb1] := by
  decode_all
theorem leaq_m64_r64_shape197 : BytesCovered [0x49, 0x8d, 0x34, 0xb7] := by
  decode_all
theorem leaq_m64_r64_shape198 : BytesCovered [0x49, 0x8d, 0x34, 0xcc] := by
  decode_all
theorem leaq_m64_r64_shape199 : BytesCovered [0x49, 0x8d, 0x3c, 0x81] := by
  decode_all
theorem leaq_m64_r64_shape200 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x40, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape201 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x42, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape202 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x43, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r11) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape203 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x44, 0x04, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r12) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape204 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x44, 0x0c, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r12) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape205 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x44, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r12) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape206 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x44, 0x97, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r15) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape207 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x44, 0xbf, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r15) (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape208 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x44, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r13) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape209 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x45, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape210 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x49, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape211 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x4a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape212 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x4c, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r12) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape213 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x4c, 0x9f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r15) (some ⟨.rbx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape214 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x4d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape215 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x50, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape216 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x52, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape217 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x54, 0x14, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r12) (some ⟨.rdx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape218 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x54, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r12) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape219 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x54, 0x3d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r13) (some ⟨.rdi, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape220 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x54, 0x97, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r15) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape221 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x55, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape222 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x5c, 0xbf, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .r15) (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape223 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x5d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape224 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x65, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsp ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape225 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x6c, 0xad, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs (some .r13) (some ⟨.rbp, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape226 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x6c, 0xb7, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs (some .r15) (some ⟨.rsi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape227 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x71, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape228 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x73, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r11) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape229 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r12) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape230 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x2c, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r12) (some ⟨.rbp, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape231 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x85, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r13) (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape232 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x87, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape233 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x8f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape234 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x95, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r13) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape235 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x97, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape236 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0x9f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.rbx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape237 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0xb5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r13) (some ⟨.rsi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape238 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x74, 0xb7, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.rsi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape239 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x78, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape240 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7c, 0x05, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r13) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape241 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7c, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r12) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape242 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7c, 0xb5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r13) (some ⟨.rsi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape243 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7c, 0xbf, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r15) (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape244 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7c, 0xc0, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r8) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape245 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7c, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r13) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape246 (b0 : Byte) : BytesCovered [0x49, 0x8d, 0x7d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape247 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x81, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape248 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x82, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape249 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x86, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape250 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x89, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape251 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x8c, 0x0e, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r14) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape252 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x8e, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape253 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x96, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape254 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0x9e, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape255 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xa2, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rsp ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape256 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xae, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape257 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xb6, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape258 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xbc, 0x06, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r14) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape259 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xbc, 0xbe, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r14) (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape260 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xbc, 0xfb, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r11) (some ⟨.rdi, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape261 (b0 b1 b2 b3 : Byte) : BytesCovered [0x49, 0x8d, 0xbe, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape262 : BytesCovered [0x4a, 0x8d, 0x04, 0x98] := by
  decode_all
theorem leaq_m64_r64_shape263 : BytesCovered [0x4a, 0x8d, 0x04, 0xa0] := by
  decode_all
theorem leaq_m64_r64_shape264 : BytesCovered [0x4a, 0x8d, 0x04, 0xa3] := by
  decode_all
theorem leaq_m64_r64_shape265 : BytesCovered [0x4a, 0x8d, 0x04, 0xa8] := by
  decode_all
theorem leaq_m64_r64_shape266 : BytesCovered [0x4a, 0x8d, 0x04, 0xc2] := by
  decode_all
theorem leaq_m64_r64_shape267 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4a, 0x8d, 0x0c, 0x8d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.r9, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape268 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4a, 0x8d, 0x0c, 0xa5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape269 : BytesCovered [0x4a, 0x8d, 0x0c, 0xc8] := by
  decode_all
theorem leaq_m64_r64_shape270 : BytesCovered [0x4a, 0x8d, 0x0c, 0xc9] := by
  decode_all
theorem leaq_m64_r64_shape271 : BytesCovered [0x4a, 0x8d, 0x0c, 0xd8] := by
  decode_all
theorem leaq_m64_r64_shape272 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4a, 0x8d, 0x0c, 0xed, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs none (some ⟨.r13, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape273 : BytesCovered [0x4a, 0x8d, 0x14, 0x2b] := by
  decode_all
theorem leaq_m64_r64_shape274 : BytesCovered [0x4a, 0x8d, 0x14, 0x92] := by
  decode_all
theorem leaq_m64_r64_shape275 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4a, 0x8d, 0x14, 0xa5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs none (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape276 : BytesCovered [0x4a, 0x8d, 0x1c, 0xac] := by
  decode_all
theorem leaq_m64_r64_shape277 : BytesCovered [0x4a, 0x8d, 0x2c, 0xab] := by
  decode_all
theorem leaq_m64_r64_shape278 : BytesCovered [0x4a, 0x8d, 0x34, 0xa3] := by
  decode_all
theorem leaq_m64_r64_shape279 : BytesCovered [0x4a, 0x8d, 0x34, 0xa4] := by
  decode_all
theorem leaq_m64_r64_shape280 : BytesCovered [0x4a, 0x8d, 0x34, 0xab] := by
  decode_all
theorem leaq_m64_r64_shape281 : BytesCovered [0x4a, 0x8d, 0x3c, 0x41] := by
  decode_all
theorem leaq_m64_r64_shape282 : BytesCovered [0x4a, 0x8d, 0x3c, 0xa4] := by
  decode_all
theorem leaq_m64_r64_shape283 : BytesCovered [0x4a, 0x8d, 0x3c, 0xaa] := by
  decode_all
theorem leaq_m64_r64_shape284 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4a, 0x8d, 0x3c, 0xad, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.r13, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape285 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4a, 0x8d, 0x3c, 0xc5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs none (some ⟨.r8, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape286 : BytesCovered [0x4a, 0x8d, 0x3c, 0xcf] := by
  decode_all
theorem leaq_m64_r64_shape287 : BytesCovered [0x4a, 0x8d, 0x3c, 0xd7] := by
  decode_all
theorem leaq_m64_r64_shape288 : BytesCovered [0x4a, 0x8d, 0x3c, 0xe7] := by
  decode_all
theorem leaq_m64_r64_shape289 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x44, 0x0b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rbx) (some ⟨.r9, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape290 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x44, 0x28, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rax) (some ⟨.r13, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape291 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x44, 0xa3, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .rbx) (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape292 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x54, 0x12, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdx) (some ⟨.r10, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape293 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x54, 0x13, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rbx) (some ⟨.r10, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape294 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x54, 0x17, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .rdi) (some ⟨.r10, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape295 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x5c, 0x12, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rdx) (some ⟨.r10, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape296 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x5c, 0x52, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .rdx) (some ⟨.r10, .x2⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape297 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x6c, 0x2c, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ss, (.regs (some .rsp) (some ⟨.r13, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape298 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x6c, 0xad, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbp ⟨.ss, (.regs (some .rbp) (some ⟨.r13, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape299 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x74, 0x2c, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rsp) (some ⟨.r13, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape300 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x74, 0xad, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ss, (.regs (some .rbp) (some ⟨.r13, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape301 (b0 : Byte) : BytesCovered [0x4a, 0x8d, 0x74, 0xc6, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .rsi) (some ⟨.r8, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape302 : BytesCovered [0x4b, 0x8d, 0x04, 0x03] := by
  decode_all
theorem leaq_m64_r64_shape303 : BytesCovered [0x4b, 0x8d, 0x04, 0x2c] := by
  decode_all
theorem leaq_m64_r64_shape304 : BytesCovered [0x4b, 0x8d, 0x0c, 0x2c] := by
  decode_all
theorem leaq_m64_r64_shape305 : BytesCovered [0x4b, 0x8d, 0x0c, 0xac] := by
  decode_all
theorem leaq_m64_r64_shape306 : BytesCovered [0x4b, 0x8d, 0x14, 0x2c] := by
  decode_all
theorem leaq_m64_r64_shape307 : BytesCovered [0x4b, 0x8d, 0x34, 0x2c] := by
  decode_all
theorem leaq_m64_r64_shape308 : BytesCovered [0x4b, 0x8d, 0x34, 0xac] := by
  decode_all
theorem leaq_m64_r64_shape309 : BytesCovered [0x4b, 0x8d, 0x3c, 0x2c] := by
  decode_all
theorem leaq_m64_r64_shape310 : BytesCovered [0x4b, 0x8d, 0x3c, 0x64] := by
  decode_all
theorem leaq_m64_r64_shape311 : BytesCovered [0x4b, 0x8d, 0x3c, 0xac] := by
  decode_all
theorem leaq_m64_r64_shape312 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x44, 0x6d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r13) (some ⟨.r13, .x2⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape313 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x44, 0xaf, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rax ⟨.ds, (.regs (some .r15) (some ⟨.r13, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape314 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x4c, 0x1a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rcx ⟨.ds, (.regs (some .r10) (some ⟨.r11, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape315 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x54, 0x1a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r10) (some ⟨.r11, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape316 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x54, 0x25, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r13) (some ⟨.r12, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape317 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x54, 0xa7, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdx ⟨.ds, (.regs (some .r15) (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape318 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x5c, 0xc1, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rbx ⟨.ds, (.regs (some .r9) (some ⟨.r8, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape319 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x74, 0x25, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r13) (some ⟨.r12, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape320 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x74, 0x8f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.r9, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape321 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x74, 0xa5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r13) (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape322 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x74, 0xa7, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape323 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x74, 0xaf, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rsi ⟨.ds, (.regs (some .r15) (some ⟨.r13, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape324 (b0 : Byte) : BytesCovered [0x4b, 0x8d, 0x7c, 0xa7, b0] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r15) (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape325 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4b, 0x8d, 0xbc, 0x0b, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .rdi ⟨.ds, (.regs (some .r11) (some ⟨.r9, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape326 : BytesCovered [0x4c, 0x8d, 0x04, 0x0a] := by
  decode_all
theorem leaq_m64_r64_shape327 : BytesCovered [0x4c, 0x8d, 0x04, 0x16] := by
  decode_all
theorem leaq_m64_r64_shape328 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x04, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs none (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape329 : BytesCovered [0x4c, 0x8d, 0x04, 0x88] := by
  decode_all
theorem leaq_m64_r64_shape330 : BytesCovered [0x4c, 0x8d, 0x04, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape331 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x05, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape332 : BytesCovered [0x4c, 0x8d, 0x0c, 0x18] := by
  decode_all
theorem leaq_m64_r64_shape333 : BytesCovered [0x4c, 0x8d, 0x0c, 0x3e] := by
  decode_all
theorem leaq_m64_r64_shape334 : BytesCovered [0x4c, 0x8d, 0x0c, 0x40] := by
  decode_all
theorem leaq_m64_r64_shape335 : BytesCovered [0x4c, 0x8d, 0x0c, 0x8b] := by
  decode_all
theorem leaq_m64_r64_shape336 : BytesCovered [0x4c, 0x8d, 0x0c, 0x8e] := by
  decode_all
theorem leaq_m64_r64_shape337 : BytesCovered [0x4c, 0x8d, 0x0c, 0xb6] := by
  decode_all
theorem leaq_m64_r64_shape338 : BytesCovered [0x4c, 0x8d, 0x0c, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape339 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x14, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs none (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape340 : BytesCovered [0x4c, 0x8d, 0x14, 0x96] := by
  decode_all
theorem leaq_m64_r64_shape341 : BytesCovered [0x4c, 0x8d, 0x14, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape342 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x14, 0xd5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs none (some ⟨.rdx, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape343 : BytesCovered [0x4c, 0x8d, 0x1c, 0x37] := by
  decode_all
theorem leaq_m64_r64_shape344 : BytesCovered [0x4c, 0x8d, 0x1c, 0x8e] := by
  decode_all
theorem leaq_m64_r64_shape345 : BytesCovered [0x4c, 0x8d, 0x1c, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape346 : BytesCovered [0x4c, 0x8d, 0x24, 0x1f] := by
  decode_all
theorem leaq_m64_r64_shape347 : BytesCovered [0x4c, 0x8d, 0x24, 0x8e] := by
  decode_all
theorem leaq_m64_r64_shape348 : BytesCovered [0x4c, 0x8d, 0x24, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape349 : BytesCovered [0x4c, 0x8d, 0x24, 0xc8] := by
  decode_all
theorem leaq_m64_r64_shape350 : BytesCovered [0x4c, 0x8d, 0x24, 0xf8] := by
  decode_all
theorem leaq_m64_r64_shape351 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x25, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape352 : BytesCovered [0x4c, 0x8d, 0x2c, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape353 : BytesCovered [0x4c, 0x8d, 0x2c, 0xf8] := by
  decode_all
theorem leaq_m64_r64_shape354 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x35, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r14 ⟨.ds, .rip, v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape355 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x40, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape356 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x41, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape357 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x42, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape358 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x44, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape359 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x45, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape360 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x47, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .rdi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape361 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x48, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape362 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x49, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape363 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x4b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape364 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x4d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape365 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x51, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape366 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x54, 0x03, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .rbx) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape367 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x54, 0x0e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .rsi) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape368 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x54, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape369 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x56, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape370 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x59, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .rcx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape371 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x5c, 0x37, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .rdi) (some ⟨.rsi, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape372 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x5c, 0x8e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .rsi) (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape373 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x5e, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .rsi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape374 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x5f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .rdi) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape375 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x60, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape376 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x63, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape377 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x64, 0x05, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape378 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x64, 0x08, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .rax) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape379 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x64, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape380 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x64, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape381 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x65, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape382 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x68, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape383 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape384 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .rbx) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape385 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6c, 0x08, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .rax) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape386 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6c, 0x15, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ss, (.regs (some .rbp) (some ⟨.rdx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape387 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6c, 0x24, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape388 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6c, 0xc5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ss, (.regs (some .rbp) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape389 (b0 : Byte) : BytesCovered [0x4c, 0x8d, 0x6d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape390 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x84, 0x24, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape391 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x85, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape392 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x8c, 0x24, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape393 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x8d, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape394 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x98, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .rax) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape395 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0x9c, 0x24, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape396 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0xa4, 0x02, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .rdx) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape397 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0xa4, 0x24, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ss, (.regs (some .rsp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape398 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0xa5, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape399 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0xaa, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .rdx) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape400 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4c, 0x8d, 0xad, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ss, (.regs (some .rbp) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape401 : BytesCovered [0x4d, 0x8d, 0x04, 0x51] := by
  decode_all
theorem leaq_m64_r64_shape402 : BytesCovered [0x4d, 0x8d, 0x04, 0x87] := by
  decode_all
theorem leaq_m64_r64_shape403 : BytesCovered [0x4d, 0x8d, 0x04, 0xbf] := by
  decode_all
theorem leaq_m64_r64_shape404 : BytesCovered [0x4d, 0x8d, 0x04, 0xc8] := by
  decode_all
theorem leaq_m64_r64_shape405 : BytesCovered [0x4d, 0x8d, 0x04, 0xf8] := by
  decode_all
theorem leaq_m64_r64_shape406 : BytesCovered [0x4d, 0x8d, 0x0c, 0x01] := by
  decode_all
theorem leaq_m64_r64_shape407 : BytesCovered [0x4d, 0x8d, 0x0c, 0x50] := by
  decode_all
theorem leaq_m64_r64_shape408 : BytesCovered [0x4d, 0x8d, 0x0c, 0x91] := by
  decode_all
theorem leaq_m64_r64_shape409 : BytesCovered [0x4d, 0x8d, 0x0c, 0xb7] := by
  decode_all
theorem leaq_m64_r64_shape410 : BytesCovered [0x4d, 0x8d, 0x0c, 0xc0] := by
  decode_all
theorem leaq_m64_r64_shape411 : BytesCovered [0x4d, 0x8d, 0x0c, 0xc8] := by
  decode_all
theorem leaq_m64_r64_shape412 : BytesCovered [0x4d, 0x8d, 0x0c, 0xd0] := by
  decode_all
theorem leaq_m64_r64_shape413 : BytesCovered [0x4d, 0x8d, 0x0c, 0xd1] := by
  decode_all
theorem leaq_m64_r64_shape414 : BytesCovered [0x4d, 0x8d, 0x14, 0x00] := by
  decode_all
theorem leaq_m64_r64_shape415 : BytesCovered [0x4d, 0x8d, 0x14, 0xc0] := by
  decode_all
theorem leaq_m64_r64_shape416 : BytesCovered [0x4d, 0x8d, 0x14, 0xc2] := by
  decode_all
theorem leaq_m64_r64_shape417 : BytesCovered [0x4d, 0x8d, 0x14, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape418 : BytesCovered [0x4d, 0x8d, 0x1a] := by
  decode_all
theorem leaq_m64_r64_shape419 : BytesCovered [0x4d, 0x8d, 0x1c, 0x4b] := by
  decode_all
theorem leaq_m64_r64_shape420 : BytesCovered [0x4d, 0x8d, 0x1c, 0xc0] := by
  decode_all
theorem leaq_m64_r64_shape421 : BytesCovered [0x4d, 0x8d, 0x1c, 0xca] := by
  decode_all
theorem leaq_m64_r64_shape422 : BytesCovered [0x4d, 0x8d, 0x24, 0x04] := by
  decode_all
theorem leaq_m64_r64_shape423 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x45, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape424 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x48, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape425 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x49, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape426 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x4b, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r11) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape427 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x4c, 0x09, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r9) (some ⟨.rcx, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape428 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x4c, 0x91, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r9) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape429 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x4c, 0xbf, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r15) (some ⟨.rdi, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape430 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x4c, 0xc0, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r8) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape431 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x50, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape432 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x52, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape433 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x54, 0x87, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r15) (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape434 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x54, 0x8f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r15) (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape435 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x54, 0x91, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r9) (some ⟨.rdx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape436 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x54, 0xc2, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r10) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape437 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x55, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape438 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x59, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape439 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x5a, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .r10) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape440 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x5c, 0x87, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .r15) (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape441 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x60, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape442 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x64, 0x04, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r12) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape443 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x64, 0x05, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r13) (some ⟨.rax, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape444 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x64, 0x84, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r12) (some ⟨.rax, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape445 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x64, 0x8f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r15) (some ⟨.rcx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape446 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x64, 0x9f, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r15) (some ⟨.rbx, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape447 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x64, 0xc4, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r12) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape448 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x65, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r13) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape449 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x68, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .r8) none), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape450 (b0 : Byte) : BytesCovered [0x4d, 0x8d, 0x6c, 0xcd, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .r13) (some ⟨.rcx, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape451 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4d, 0x8d, 0x86, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape452 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4d, 0x8d, 0x8c, 0xc6, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r14) (some ⟨.rax, .x8⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape453 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4d, 0x8d, 0x91, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ds, (.regs (some .r9) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape454 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4d, 0x8d, 0xae, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .r14) none), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape455 : BytesCovered [0x4e, 0x8d, 0x04, 0xd8] := by
  decode_all
theorem leaq_m64_r64_shape456 : BytesCovered [0x4e, 0x8d, 0x0c, 0x00] := by
  decode_all
theorem leaq_m64_r64_shape457 : BytesCovered [0x4e, 0x8d, 0x0c, 0x28] := by
  decode_all
theorem leaq_m64_r64_shape458 : BytesCovered [0x4e, 0x8d, 0x0c, 0x46] := by
  decode_all
theorem leaq_m64_r64_shape459 : BytesCovered [0x4e, 0x8d, 0x0c, 0x88] := by
  decode_all
theorem leaq_m64_r64_shape460 : BytesCovered [0x4e, 0x8d, 0x14, 0x08] := by
  decode_all
theorem leaq_m64_r64_shape461 : BytesCovered [0x4e, 0x8d, 0x14, 0x48] := by
  decode_all
theorem leaq_m64_r64_shape462 : BytesCovered [0x4e, 0x8d, 0x2c, 0xe0] := by
  decode_all
theorem leaq_m64_r64_shape463 (b0 : Byte) : BytesCovered [0x4e, 0x8d, 0x4c, 0xc9, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .rcx) (some ⟨.r9, .x8⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape464 (b0 : Byte) : BytesCovered [0x4e, 0x8d, 0x54, 0xad, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r10 ⟨.ss, (.regs (some .rbp) (some ⟨.r13, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape465 (b0 : Byte) : BytesCovered [0x4e, 0x8d, 0x5c, 0x9d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ss, (.regs (some .rbp) (some ⟨.r11, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape466 : BytesCovered [0x4f, 0x8d, 0x04, 0x87] := by
  decode_all
theorem leaq_m64_r64_shape467 : BytesCovered [0x4f, 0x8d, 0x04, 0xc1] := by
  decode_all
theorem leaq_m64_r64_shape468 : BytesCovered [0x4f, 0x8d, 0x04, 0xd0] := by
  decode_all
theorem leaq_m64_r64_shape469 : BytesCovered [0x4f, 0x8d, 0x04, 0xd3] := by
  decode_all
theorem leaq_m64_r64_shape470 : BytesCovered [0x4f, 0x8d, 0x04, 0xd8] := by
  decode_all
theorem leaq_m64_r64_shape471 : BytesCovered [0x4f, 0x8d, 0x0c, 0x02] := by
  decode_all
theorem leaq_m64_r64_shape472 : BytesCovered [0x4f, 0x8d, 0x0c, 0x49] := by
  decode_all
theorem leaq_m64_r64_shape473 : BytesCovered [0x4f, 0x8d, 0x0c, 0x8f] := by
  decode_all
theorem leaq_m64_r64_shape474 : BytesCovered [0x4f, 0x8d, 0x0c, 0xa9] := by
  decode_all
theorem leaq_m64_r64_shape475 : BytesCovered [0x4f, 0x8d, 0x0c, 0xc9] := by
  decode_all
theorem leaq_m64_r64_shape476 : BytesCovered [0x4f, 0x8d, 0x0c, 0xd0] := by
  decode_all
theorem leaq_m64_r64_shape477 : BytesCovered [0x4f, 0x8d, 0x0c, 0xe0] := by
  decode_all
theorem leaq_m64_r64_shape478 : BytesCovered [0x4f, 0x8d, 0x14, 0xd0] := by
  decode_all
theorem leaq_m64_r64_shape479 : BytesCovered [0x4f, 0x8d, 0x1c, 0x8f] := by
  decode_all
theorem leaq_m64_r64_shape480 : BytesCovered [0x4f, 0x8d, 0x1c, 0x9f] := by
  decode_all
theorem leaq_m64_r64_shape481 (b0 : Byte) : BytesCovered [0x4f, 0x8d, 0x5c, 0x01, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .r9) (some ⟨.r8, .x1⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape482 (b0 : Byte) : BytesCovered [0x4f, 0x8d, 0x5c, 0x87, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r11 ⟨.ds, (.regs (some .r15) (some ⟨.r8, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape483 (b0 : Byte) : BytesCovered [0x4f, 0x8d, 0x64, 0xa5, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r12 ⟨.ds, (.regs (some .r13) (some ⟨.r12, .x4⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape484 (b0 : Byte) : BytesCovered [0x4f, 0x8d, 0x6c, 0x6d, b0] := by
  decode_imm (fun v => .move (.lea .b64 .r13 ⟨.ds, (.regs (some .r13) (some ⟨.r13, .x2⟩)), v, .b64⟩)) by relD_dispS 1 [b0] rfl (by decide) over
theorem leaq_m64_r64_shape485 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4f, 0x8d, 0x84, 0x06, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r8 ⟨.ds, (.regs (some .r14) (some ⟨.r8, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over
theorem leaq_m64_r64_shape486 (b0 b1 b2 b3 : Byte) : BytesCovered [0x4f, 0x8d, 0x8c, 0x0e, b0, b1, b2, b3] := by
  decode_imm (fun v => .move (.lea .b64 .r9 ⟨.ds, (.regs (some .r14) (some ⟨.r9, .x1⟩)), v, .b64⟩)) by relD_dispS 4 [b0, b1, b2, b3] rfl (by decide) over

def leaq_m64_r64_0 : List (List Byte) := [
  [0x48, 0x8d, 0x04, 0x0e],
  [0x48, 0x8d, 0x04, 0x0f],
  [0x48, 0x8d, 0x04, 0x36],
  [0x48, 0x8d, 0x04, 0x37],
  [0x48, 0x8d, 0x04, 0x38],
  [0x48, 0x8d, 0x04, 0x41],
  [0x48, 0x8d, 0x04, 0x42],
  [0x48, 0x8d, 0x04, 0x48],
  [0x48, 0x8d, 0x04, 0x4e],
  [0x48, 0x8d, 0x04, 0x80],
  [0x48, 0x8d, 0x04, 0x85, 0x04, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0x95, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0xbd, 0x00, 0x14, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0xbd, 0x00, 0x28, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0xbd, 0x00, 0x3c, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0xbd, 0x00, 0x52, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0xc1],
  [0x48, 0x8d, 0x04, 0xc2],
  [0x48, 0x8d, 0x04, 0xc6],
  [0x48, 0x8d, 0x04, 0xc8],
  [0x48, 0x8d, 0x04, 0xca],
  [0x48, 0x8d, 0x04, 0xd0],
  [0x48, 0x8d, 0x04, 0xd5, 0xf8, 0xff, 0xff, 0xff],
  [0x48, 0x8d, 0x04, 0xf5, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x04, 0xf8],
  [0x48, 0x8d, 0x05, 0x48, 0x7e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0x60, 0x80, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0x78, 0x81, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0x90, 0x83, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0xaa, 0x1c, 0x00, 0x10],
  [0x48, 0x8d, 0x05, 0xb7, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0xc2, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0xcd, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0xef, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x05, 0xf0, 0x82, 0xfe, 0x0f],
  [0x48, 0x8d, 0x0c, 0x1a],
  [0x48, 0x8d, 0x0c, 0x1f],
  [0x48, 0x8d, 0x0c, 0x32],
  [0x48, 0x8d, 0x0c, 0x4a],
  [0x48, 0x8d, 0x0c, 0x4d, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0x56],
  [0x48, 0x8d, 0x0c, 0x7a],
  [0x48, 0x8d, 0x0c, 0x81],
  [0x48, 0x8d, 0x0c, 0x85, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0x85, 0x2f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0x8d, 0x07, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0x8d, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0x8d, 0x2f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0xad, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0xad, 0x13, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0xb5, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0xc1],
  [0x48, 0x8d, 0x0c, 0xc5, 0x3f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0c, 0xca],
  [0x48, 0x8d, 0x0c, 0xd0],
  [0x48, 0x8d, 0x0c, 0xd5, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x0d, 0xae, 0x60, 0xfe, 0x0f],
  [0x48, 0x8d, 0x0d, 0xb1, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x14, 0x0f],
  [0x48, 0x8d, 0x14, 0x2f],
  [0x48, 0x8d, 0x14, 0x49],
  [0x48, 0x8d, 0x14, 0x4d, 0x04, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x14, 0x8a],
  [0x48, 0x8d, 0x14, 0x9d, 0x00, 0x14, 0x00, 0x00],
  [0x48, 0x8d, 0x14, 0xaa],
  [0x48, 0x8d, 0x14, 0xc1],
  [0x48, 0x8d, 0x14, 0xc2],
  [0x48, 0x8d, 0x14, 0xd1],
  [0x48, 0x8d, 0x14, 0xd6],
  [0x48, 0x8d, 0x14, 0xf5, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x15, 0x03, 0x70, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x0e, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x1b, 0x6f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x1c, 0x66, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x32, 0x6e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x3e, 0x6f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x42, 0x66, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x45, 0x70, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x53, 0x6e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x56, 0x73, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x5b, 0x86, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x5d, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x61, 0x6f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x76, 0x6e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x79, 0x73, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x84, 0x6f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x85, 0x66, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0x8a, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xa5, 0x6e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xaf, 0x66, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xb0, 0x67, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xc1, 0x6f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xcb, 0x6e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xcd, 0x6d, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xe4, 0x6f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xe6, 0x66, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xf0, 0x6d, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xf5, 0x6e, 0xfe, 0x0f],
  [0x48, 0x8d, 0x15, 0xf6, 0x65, 0xfe, 0x0f],
  [0x48, 0x8d, 0x1c, 0x8e]]

theorem leaq_m64_r64_0_covered : ∀ bs ∈ leaq_m64_r64_0, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape1, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape2, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape3, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape4, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape5, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape6, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape7, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape9, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape10 0x04 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape11 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape12 0x00 0x14 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape12 0x00 0x28 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape12 0x00 0x3c 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape12 0x00 0x52 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape13, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape14, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape15, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape16, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape17, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape18, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape19 0xf8 0xff 0xff 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape20 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape21, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0x48 0x7e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0x60 0x80 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0x78 0x81 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0x90 0x83 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0xaa 0x1c 0x00 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0xb7 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0xc2 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0xcd 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0xef 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape22 0xf0 0x82 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape23, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape24, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape25, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape26, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape27 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape29, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape31 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape31 0x2f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape32 0x07 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape32 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape32 0x2f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape33 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape33 0x13 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape34 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape35, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape36 0x3f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape37, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape38, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape39 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape40 0xae 0x60 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape40 0xb1 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape41, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape42, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape43, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape44 0x04 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape45, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape46 0x00 0x14 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape47, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape48, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape49, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape51, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape52 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x03 0x70 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x0e 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x1b 0x6f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x1c 0x66 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x32 0x6e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x3e 0x6f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x42 0x66 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x45 0x70 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x53 0x6e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x56 0x73 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x5b 0x86 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x5d 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x61 0x6f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x76 0x6e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x79 0x73 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x84 0x6f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x85 0x66 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0x8a 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xa5 0x6e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xaf 0x66 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xb0 0x67 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xc1 0x6f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xcb 0x6e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xcd 0x6d 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xe4 0x6f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xe6 0x66 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xf0 0x6d 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xf5 0x6e 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape53 0xf6 0x65 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape54, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_1 : List (List Byte) := [
  [0x48, 0x8d, 0x1c, 0xc8],
  [0x48, 0x8d, 0x1c, 0xca],
  [0x48, 0x8d, 0x1c, 0xcb],
  [0x48, 0x8d, 0x1c, 0xf8],
  [0x48, 0x8d, 0x1d, 0x33, 0xea, 0xff, 0x0f],
  [0x48, 0x8d, 0x2c, 0x37],
  [0x48, 0x8d, 0x2c, 0x39],
  [0x48, 0x8d, 0x2c, 0xad, 0x0f, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x2d, 0x1d, 0x7f, 0xfe, 0x0f],
  [0x48, 0x8d, 0x2d, 0x9c, 0x7d, 0xfe, 0x0f],
  [0x48, 0x8d, 0x34, 0x08],
  [0x48, 0x8d, 0x34, 0x84],
  [0x48, 0x8d, 0x34, 0x86],
  [0x48, 0x8d, 0x34, 0x94],
  [0x48, 0x8d, 0x34, 0x96],
  [0x48, 0x8d, 0x34, 0xc6],
  [0x48, 0x8d, 0x34, 0xca],
  [0x48, 0x8d, 0x34, 0xf0],
  [0x48, 0x8d, 0x34, 0xf1],
  [0x48, 0x8d, 0x34, 0xf2],
  [0x48, 0x8d, 0x34, 0xf7],
  [0x48, 0x8d, 0x35, 0x54, 0x0f, 0x00, 0x00],
  [0x48, 0x8d, 0x35, 0x59, 0x0e, 0x00, 0x00],
  [0x48, 0x8d, 0x35, 0x9f, 0x84, 0xfe, 0x0f],
  [0x48, 0x8d, 0x35, 0xb4, 0x7d, 0xfe, 0x0f],
  [0x48, 0x8d, 0x35, 0xb9, 0x84, 0xfe, 0x0f],
  [0x48, 0x8d, 0x35, 0xc6, 0x84, 0xfe, 0x0f],
  [0x48, 0x8d, 0x35, 0xf1, 0x0c, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0x24],
  [0x48, 0x8d, 0x3c, 0x33],
  [0x48, 0x8d, 0x3c, 0x40],
  [0x48, 0x8d, 0x3c, 0x76],
  [0x48, 0x8d, 0x3c, 0x85, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0x87],
  [0x48, 0x8d, 0x3c, 0x8d, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0x8f],
  [0x48, 0x8d, 0x3c, 0xad, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xb5, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xbd, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xbd, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xbd, 0x10, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xbd, 0x18, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xbd, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xc7],
  [0x48, 0x8d, 0x3c, 0xca],
  [0x48, 0x8d, 0x3c, 0xdd, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xed, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3c, 0xf2],
  [0x48, 0x8d, 0x3c, 0xfa],
  [0x48, 0x8d, 0x3c, 0xfd, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x3d, 0x0c, 0xdb, 0xff, 0x0f],
  [0x48, 0x8d, 0x3d, 0x92, 0x17, 0x00, 0x10],
  [0x48, 0x8d, 0x40, 0x01],
  [0x48, 0x8d, 0x40, 0x03],
  [0x48, 0x8d, 0x40, 0x08],
  [0x48, 0x8d, 0x41, 0x01],
  [0x48, 0x8d, 0x41, 0x05],
  [0x48, 0x8d, 0x41, 0x28],
  [0x48, 0x8d, 0x41, 0xff],
  [0x48, 0x8d, 0x42, 0x08],
  [0x48, 0x8d, 0x42, 0x20],
  [0x48, 0x8d, 0x43, 0x08],
  [0x48, 0x8d, 0x43, 0x10],
  [0x48, 0x8d, 0x43, 0x18],
  [0x48, 0x8d, 0x43, 0x50],
  [0x48, 0x8d, 0x44, 0x00, 0x01],
  [0x48, 0x8d, 0x44, 0x05, 0x10],
  [0x48, 0x8d, 0x44, 0x08, 0x08],
  [0x48, 0x8d, 0x44, 0x16, 0x01],
  [0x48, 0x8d, 0x44, 0x24, 0x20],
  [0x48, 0x8d, 0x44, 0x24, 0x30],
  [0x48, 0x8d, 0x44, 0x24, 0xf8],
  [0x48, 0x8d, 0x44, 0x2b, 0x08],
  [0x48, 0x8d, 0x44, 0x90, 0x04],
  [0x48, 0x8d, 0x44, 0xc1, 0x04],
  [0x48, 0x8d, 0x45, 0x04],
  [0x48, 0x8d, 0x45, 0x28],
  [0x48, 0x8d, 0x45, 0x50],
  [0x48, 0x8d, 0x45, 0xbf],
  [0x48, 0x8d, 0x46, 0x01],
  [0x48, 0x8d, 0x47, 0x01],
  [0x48, 0x8d, 0x47, 0x08],
  [0x48, 0x8d, 0x47, 0x50],
  [0x48, 0x8d, 0x48, 0x08],
  [0x48, 0x8d, 0x48, 0x50],
  [0x48, 0x8d, 0x48, 0xff],
  [0x48, 0x8d, 0x49, 0x01],
  [0x48, 0x8d, 0x49, 0x02],
  [0x48, 0x8d, 0x49, 0x03],
  [0x48, 0x8d, 0x4a, 0x02],
  [0x48, 0x8d, 0x4a, 0x10],
  [0x48, 0x8d, 0x4a, 0xff],
  [0x48, 0x8d, 0x4b, 0x08],
  [0x48, 0x8d, 0x4b, 0x58],
  [0x48, 0x8d, 0x4c, 0x0b, 0x20],
  [0x48, 0x8d, 0x4c, 0x24, 0xe0],
  [0x48, 0x8d, 0x4c, 0x8d, 0x00],
  [0x48, 0x8d, 0x4c, 0x91, 0x08],
  [0x48, 0x8d, 0x4c, 0xc1, 0x08],
  [0x48, 0x8d, 0x4d, 0x50]]

theorem leaq_m64_r64_1_covered : ∀ bs ∈ leaq_m64_r64_1, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape55, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape56, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape57, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape58, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape59 0x33 0xea 0xff 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape60, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape61, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape62 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape63 0x1d 0x7f 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape63 0x9c 0x7d 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape64, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape65, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape66, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape67, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape68, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape69, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape70, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape71, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape72, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape73, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape74, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0x54 0x0f 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0x59 0x0e 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0x9f 0x84 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0xb4 0x7d 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0xb9 0x84 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0xc6 0x84 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape75 0xf1 0x0c 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape76, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape77, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape78, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape79, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape80 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape81, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape82 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape83, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape84 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape85 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape86 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape86 0x08 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape86 0x10 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape86 0x18 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape86 0x28 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape87, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape88, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape89 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape90 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape91, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape92, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape93 0x08 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape94 0x0c 0xdb 0xff 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape94 0x92 0x17 0x00 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape95 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape95 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape95 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape96 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape96 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape96 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape96 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape97 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape97 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape98 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape98 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape98 0x18, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape98 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape99 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape100 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape101 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape102 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape103 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape103 0x30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape103 0xf8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape104 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape105 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape106 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape107 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape107 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape107 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape107 0xbf, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape108 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape109 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape109 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape109 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape110 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape110 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape110 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape111 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape111 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape111 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape112 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape112 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape112 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape113 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape113 0x58, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape114 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape115 0xe0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape116 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape117 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape118 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape119 0x50, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_2 : List (List Byte) := [
  [0x48, 0x8d, 0x4e, 0x01],
  [0x48, 0x8d, 0x4e, 0x02],
  [0x48, 0x8d, 0x4e, 0x04],
  [0x48, 0x8d, 0x4e, 0x07],
  [0x48, 0x8d, 0x4e, 0xff],
  [0x48, 0x8d, 0x4f, 0x07],
  [0x48, 0x8d, 0x50, 0x01],
  [0x48, 0x8d, 0x50, 0x08],
  [0x48, 0x8d, 0x50, 0x10],
  [0x48, 0x8d, 0x50, 0xff],
  [0x48, 0x8d, 0x51, 0x01],
  [0x48, 0x8d, 0x51, 0x02],
  [0x48, 0x8d, 0x51, 0x04],
  [0x48, 0x8d, 0x51, 0x10],
  [0x48, 0x8d, 0x51, 0xff],
  [0x48, 0x8d, 0x53, 0x01],
  [0x48, 0x8d, 0x53, 0x02],
  [0x48, 0x8d, 0x53, 0x20],
  [0x48, 0x8d, 0x53, 0x2a],
  [0x48, 0x8d, 0x53, 0x2b],
  [0x48, 0x8d, 0x53, 0x2f],
  [0x48, 0x8d, 0x53, 0x31],
  [0x48, 0x8d, 0x53, 0x50],
  [0x48, 0x8d, 0x54, 0x02, 0x08],
  [0x48, 0x8d, 0x54, 0x0a, 0xf8],
  [0x48, 0x8d, 0x54, 0x10, 0x01],
  [0x48, 0x8d, 0x54, 0x13, 0x0e],
  [0x48, 0x8d, 0x54, 0x24, 0x20],
  [0x48, 0x8d, 0x54, 0x24, 0x30],
  [0x48, 0x8d, 0x54, 0xf2, 0x01],
  [0x48, 0x8d, 0x55, 0x01],
  [0x48, 0x8d, 0x55, 0x20],
  [0x48, 0x8d, 0x56, 0x05],
  [0x48, 0x8d, 0x57, 0x01],
  [0x48, 0x8d, 0x57, 0x02],
  [0x48, 0x8d, 0x57, 0x04],
  [0x48, 0x8d, 0x57, 0x05],
  [0x48, 0x8d, 0x57, 0x06],
  [0x48, 0x8d, 0x57, 0x08],
  [0x48, 0x8d, 0x57, 0x09],
  [0x48, 0x8d, 0x57, 0x0d],
  [0x48, 0x8d, 0x57, 0x0f],
  [0x48, 0x8d, 0x5a, 0x01],
  [0x48, 0x8d, 0x5a, 0x02],
  [0x48, 0x8d, 0x5a, 0x03],
  [0x48, 0x8d, 0x5a, 0x04],
  [0x48, 0x8d, 0x5a, 0x08],
  [0x48, 0x8d, 0x5a, 0x1b],
  [0x48, 0x8d, 0x5c, 0x03, 0x04],
  [0x48, 0x8d, 0x5c, 0x83, 0x08],
  [0x48, 0x8d, 0x5e, 0x08],
  [0x48, 0x8d, 0x5f, 0x01],
  [0x48, 0x8d, 0x5f, 0x06],
  [0x48, 0x8d, 0x5f, 0x07],
  [0x48, 0x8d, 0x5f, 0x08],
  [0x48, 0x8d, 0x65, 0x28],
  [0x48, 0x8d, 0x65, 0x48],
  [0x48, 0x8d, 0x68, 0x08],
  [0x48, 0x8d, 0x6c, 0x08, 0x08],
  [0x48, 0x8d, 0x6c, 0x24, 0x20],
  [0x48, 0x8d, 0x6c, 0x24, 0x30],
  [0x48, 0x8d, 0x6c, 0xc5, 0x00],
  [0x48, 0x8d, 0x6c, 0xcd, 0x00],
  [0x48, 0x8d, 0x6d, 0x01],
  [0x48, 0x8d, 0x6e, 0x04],
  [0x48, 0x8d, 0x6e, 0x08],
  [0x48, 0x8d, 0x70, 0x08],
  [0x48, 0x8d, 0x71, 0x08],
  [0x48, 0x8d, 0x72, 0xff],
  [0x48, 0x8d, 0x73, 0x01],
  [0x48, 0x8d, 0x74, 0x05, 0x00],
  [0x48, 0x8d, 0x74, 0x1e, 0x08],
  [0x48, 0x8d, 0x74, 0x24, 0x04],
  [0x48, 0x8d, 0x74, 0x24, 0x08],
  [0x48, 0x8d, 0x74, 0x24, 0x0c],
  [0x48, 0x8d, 0x74, 0x24, 0x10],
  [0x48, 0x8d, 0x74, 0x24, 0x30],
  [0x48, 0x8d, 0x74, 0x36, 0x04],
  [0x48, 0x8d, 0x74, 0x36, 0x0a],
  [0x48, 0x8d, 0x74, 0x95, 0x00],
  [0x48, 0x8d, 0x74, 0xac, 0x04],
  [0x48, 0x8d, 0x74, 0xf5, 0x00],
  [0x48, 0x8d, 0x75, 0x01],
  [0x48, 0x8d, 0x75, 0x10],
  [0x48, 0x8d, 0x75, 0x18],
  [0x48, 0x8d, 0x75, 0x48],
  [0x48, 0x8d, 0x76, 0x08],
  [0x48, 0x8d, 0x78, 0x02],
  [0x48, 0x8d, 0x78, 0x04],
  [0x48, 0x8d, 0x78, 0x08],
  [0x48, 0x8d, 0x79, 0x02],
  [0x48, 0x8d, 0x7a, 0x01],
  [0x48, 0x8d, 0x7a, 0x04],
  [0x48, 0x8d, 0x7a, 0x06],
  [0x48, 0x8d, 0x7a, 0x07],
  [0x48, 0x8d, 0x7a, 0x08],
  [0x48, 0x8d, 0x7a, 0x09],
  [0x48, 0x8d, 0x7a, 0x0a],
  [0x48, 0x8d, 0x7a, 0x0b],
  [0x48, 0x8d, 0x7a, 0x0c]]

theorem leaq_m64_r64_2_covered : ∀ bs ∈ leaq_m64_r64_2, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape120 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape120 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape120 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape120 0x07, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape120 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape121 0x07, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape122 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape122 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape122 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape122 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape123 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape123 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape123 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape123 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape123 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x2a, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x2b, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x2f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x31, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape124 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape125 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape126 0xf8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape127 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape128 0x0e, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape129 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape129 0x30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape130 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape131 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape131 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape132 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x09, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x0d, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape133 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape134 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape134 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape134 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape134 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape134 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape134 0x1b, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape135 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape136 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape137 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape138 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape138 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape138 0x07, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape138 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape139 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape139 0x48, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape140 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape141 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape142 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape142 0x30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape143 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape144 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape145 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape146 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape146 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape147 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape148 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape149 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape150 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape151 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape152 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape153 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape153 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape153 0x0c, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape153 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape153 0x30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape154 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape154 0x0a, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape155 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape156 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape157 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape158 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape158 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape158 0x18, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape158 0x48, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape159 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape160 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape160 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape160 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape161 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x07, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x09, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x0a, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x0b, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x0c, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_3 : List (List Byte) := [
  [0x48, 0x8d, 0x7a, 0x0e],
  [0x48, 0x8d, 0x7a, 0x0f],
  [0x48, 0x8d, 0x7a, 0x10],
  [0x48, 0x8d, 0x7a, 0x14],
  [0x48, 0x8d, 0x7a, 0x16],
  [0x48, 0x8d, 0x7a, 0xf8],
  [0x48, 0x8d, 0x7b, 0x01],
  [0x48, 0x8d, 0x7b, 0x05],
  [0x48, 0x8d, 0x7b, 0x06],
  [0x48, 0x8d, 0x7b, 0x07],
  [0x48, 0x8d, 0x7b, 0x08],
  [0x48, 0x8d, 0x7b, 0x0e],
  [0x48, 0x8d, 0x7b, 0x11],
  [0x48, 0x8d, 0x7b, 0x1a],
  [0x48, 0x8d, 0x7c, 0x05, 0x00],
  [0x48, 0x8d, 0x7c, 0x16, 0xff],
  [0x48, 0x8d, 0x7c, 0x24, 0x10],
  [0x48, 0x8d, 0x7c, 0x24, 0x20],
  [0x48, 0x8d, 0x7c, 0x24, 0x30],
  [0x48, 0x8d, 0x7c, 0x24, 0x58],
  [0x48, 0x8d, 0x7c, 0x6d, 0x00],
  [0x48, 0x8d, 0x7c, 0xc5, 0x00],
  [0x48, 0x8d, 0x7c, 0xca, 0x04],
  [0x48, 0x8d, 0x7c, 0xfd, 0x00],
  [0x48, 0x8d, 0x7d, 0x01],
  [0x48, 0x8d, 0x7d, 0x04],
  [0x48, 0x8d, 0x7e, 0x02],
  [0x48, 0x8d, 0x7e, 0x04],
  [0x48, 0x8d, 0x7e, 0x10],
  [0x48, 0x8d, 0x84, 0x05, 0x48, 0x01, 0x00, 0x00],
  [0x48, 0x8d, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00],
  [0x48, 0x8d, 0x85, 0x00, 0x38, 0x00, 0x00],
  [0x48, 0x8d, 0x85, 0x00, 0x3f, 0x00, 0x00],
  [0x48, 0x8d, 0x85, 0x30, 0x61, 0x00, 0x00],
  [0x48, 0x8d, 0x85, 0x80, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x85, 0x88, 0x00, 0x00, 0x00],
  [0x48, 0x8d, 0x85, 0xa0, 0xad, 0x03, 0x00],
  [0x48, 0x8d, 0x88, 0x00, 0x00, 0x00, 0x04],
  [0x48, 0x8d, 0x88, 0x00, 0x00, 0x00, 0x10],
  [0x48, 0x8d, 0x88, 0x00, 0x00, 0xee, 0x33],
  [0x48, 0x8d, 0x89, 0x00, 0x01, 0x00, 0x00],
  [0x48, 0x8d, 0x8c, 0x0d, 0x48, 0x01, 0x00, 0x00],
  [0x48, 0x8d, 0x8c, 0x24, 0x00, 0x00, 0x80, 0xfe],
  [0x48, 0x8d, 0x8d, 0x30, 0x61, 0x00, 0x00],
  [0x48, 0x8d, 0x94, 0x32, 0x00, 0x00, 0x00, 0x01],
  [0x48, 0x8d, 0xa5, 0xc8, 0x00, 0x00, 0x00],
  [0x49, 0x8d, 0x04, 0x2c],
  [0x49, 0x8d, 0x04, 0x38],
  [0x49, 0x8d, 0x04, 0xc0],
  [0x49, 0x8d, 0x04, 0xc2],
  [0x49, 0x8d, 0x04, 0xc3],
  [0x49, 0x8d, 0x0c, 0x01],
  [0x49, 0x8d, 0x0c, 0xaf],
  [0x49, 0x8d, 0x14, 0x4b],
  [0x49, 0x8d, 0x14, 0x87],
  [0x49, 0x8d, 0x14, 0xaf],
  [0x49, 0x8d, 0x14, 0xd1],
  [0x49, 0x8d, 0x2c, 0xc0],
  [0x49, 0x8d, 0x34, 0x87],
  [0x49, 0x8d, 0x34, 0xb1],
  [0x49, 0x8d, 0x34, 0xb7],
  [0x49, 0x8d, 0x34, 0xcc],
  [0x49, 0x8d, 0x3c, 0x81],
  [0x49, 0x8d, 0x40, 0x18],
  [0x49, 0x8d, 0x42, 0x04],
  [0x49, 0x8d, 0x43, 0x03],
  [0x49, 0x8d, 0x44, 0x04, 0x20],
  [0x49, 0x8d, 0x44, 0x0c, 0x01],
  [0x49, 0x8d, 0x44, 0x24, 0x10],
  [0x49, 0x8d, 0x44, 0x97, 0x10],
  [0x49, 0x8d, 0x44, 0xbf, 0x08],
  [0x49, 0x8d, 0x44, 0xc5, 0x00],
  [0x49, 0x8d, 0x45, 0x01],
  [0x49, 0x8d, 0x45, 0x04],
  [0x49, 0x8d, 0x45, 0x18],
  [0x49, 0x8d, 0x49, 0x02],
  [0x49, 0x8d, 0x49, 0x03],
  [0x49, 0x8d, 0x49, 0x04],
  [0x49, 0x8d, 0x4a, 0x06],
  [0x49, 0x8d, 0x4c, 0x24, 0x01],
  [0x49, 0x8d, 0x4c, 0x9f, 0x10],
  [0x49, 0x8d, 0x4d, 0x01],
  [0x49, 0x8d, 0x50, 0x04],
  [0x49, 0x8d, 0x50, 0x10],
  [0x49, 0x8d, 0x52, 0x04],
  [0x49, 0x8d, 0x54, 0x14, 0x28],
  [0x49, 0x8d, 0x54, 0x24, 0x01],
  [0x49, 0x8d, 0x54, 0x24, 0x28],
  [0x49, 0x8d, 0x54, 0x24, 0x58],
  [0x49, 0x8d, 0x54, 0x24, 0xff],
  [0x49, 0x8d, 0x54, 0x3d, 0x00],
  [0x49, 0x8d, 0x54, 0x97, 0x10],
  [0x49, 0x8d, 0x55, 0x01],
  [0x49, 0x8d, 0x5c, 0xbf, 0x10],
  [0x49, 0x8d, 0x5d, 0xff],
  [0x49, 0x8d, 0x65, 0x28],
  [0x49, 0x8d, 0x6c, 0xad, 0x04],
  [0x49, 0x8d, 0x6c, 0xb7, 0x10],
  [0x49, 0x8d, 0x71, 0xff],
  [0x49, 0x8d, 0x73, 0x10]]

theorem leaq_m64_r64_3_covered : ∀ bs ∈ leaq_m64_r64_3, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x0e, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x14, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0x16, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape162 0xf8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x05, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x07, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x0e, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x11, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape163 0x1a, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape164 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape165 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape166 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape166 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape166 0x30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape166 0x58, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape167 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape168 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape169 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape170 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape171 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape171 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape172 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape172 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape172 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape173 0x48 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape174 0x48 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape175 0x00 0x38 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape175 0x00 0x3f 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape175 0x30 0x61 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape175 0x80 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape175 0x88 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape175 0xa0 0xad 0x03 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape176 0x00 0x00 0x00 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape176 0x00 0x00 0x00 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape176 0x00 0x00 0xee 0x33, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape177 0x00 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape178 0x48 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape179 0x00 0x00 0x80 0xfe, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape180 0x30 0x61 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape181 0x00 0x00 0x00 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape182 0xc8 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape183, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape184, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape185, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape186, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape187, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape188, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape189, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape190, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape191, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape192, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape193, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape194, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape195, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape196, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape197, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape198, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape199, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape200 0x18, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape201 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape202 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape203 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape204 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape205 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape206 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape207 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape208 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape209 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape209 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape209 0x18, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape210 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape210 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape210 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape211 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape212 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape213 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape214 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape215 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape215 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape216 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape217 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape218 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape218 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape218 0x58, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape218 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape219 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape220 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape221 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape222 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape223 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape224 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape225 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape226 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape227 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape228 0x10, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_4 : List (List Byte) := [
  [0x49, 0x8d, 0x74, 0x24, 0x01],
  [0x49, 0x8d, 0x74, 0x24, 0x20],
  [0x49, 0x8d, 0x74, 0x2c, 0xff],
  [0x49, 0x8d, 0x74, 0x85, 0x00],
  [0x49, 0x8d, 0x74, 0x87, 0x10],
  [0x49, 0x8d, 0x74, 0x8f, 0x10],
  [0x49, 0x8d, 0x74, 0x95, 0x00],
  [0x49, 0x8d, 0x74, 0x97, 0x10],
  [0x49, 0x8d, 0x74, 0x9f, 0x10],
  [0x49, 0x8d, 0x74, 0xb5, 0x00],
  [0x49, 0x8d, 0x74, 0xb7, 0x10],
  [0x49, 0x8d, 0x78, 0x01],
  [0x49, 0x8d, 0x78, 0x04],
  [0x49, 0x8d, 0x7c, 0x05, 0xfc],
  [0x49, 0x8d, 0x7c, 0x24, 0x04],
  [0x49, 0x8d, 0x7c, 0x24, 0x08],
  [0x49, 0x8d, 0x7c, 0xb5, 0x00],
  [0x49, 0x8d, 0x7c, 0xbf, 0x10],
  [0x49, 0x8d, 0x7c, 0xc0, 0x04],
  [0x49, 0x8d, 0x7c, 0xc5, 0x00],
  [0x49, 0x8d, 0x7d, 0x01],
  [0x49, 0x8d, 0x7d, 0x04],
  [0x49, 0x8d, 0x7d, 0xfd],
  [0x49, 0x8d, 0x7d, 0xff],
  [0x49, 0x8d, 0x81, 0x30, 0x61, 0x00, 0x00],
  [0x49, 0x8d, 0x82, 0x00, 0x40, 0x00, 0x00],
  [0x49, 0x8d, 0x86, 0x00, 0x50, 0x00, 0x00],
  [0x49, 0x8d, 0x86, 0x00, 0x53, 0x00, 0x00],
  [0x49, 0x8d, 0x86, 0x60, 0x03, 0x00, 0x00],
  [0x49, 0x8d, 0x86, 0x80, 0x51, 0x00, 0x00],
  [0x49, 0x8d, 0x89, 0x10, 0x22, 0x5b, 0xfe],
  [0x49, 0x8d, 0x8c, 0x0e, 0x00, 0x00, 0x40, 0x02],
  [0x49, 0x8d, 0x8e, 0x00, 0x00, 0x20, 0x00],
  [0x49, 0x8d, 0x8e, 0x00, 0x00, 0x21, 0x00],
  [0x49, 0x8d, 0x8e, 0x00, 0x00, 0x24, 0x00],
  [0x49, 0x8d, 0x8e, 0x00, 0x05, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x00, 0x35, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x00, 0x36, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x40, 0x21, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x80, 0x23, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x80, 0x31, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x80, 0x33, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x80, 0x35, 0x00, 0x00],
  [0x49, 0x8d, 0x8e, 0x80, 0x36, 0x00, 0x00],
  [0x49, 0x8d, 0x96, 0x00, 0x20, 0x21, 0x00],
  [0x49, 0x8d, 0x96, 0x00, 0x20, 0x24, 0x00],
  [0x49, 0x8d, 0x96, 0x00, 0x80, 0x20, 0x00],
  [0x49, 0x8d, 0x9e, 0x00, 0x00, 0x80, 0x10],
  [0x49, 0x8d, 0xa2, 0x00, 0x00, 0x20, 0x00],
  [0x49, 0x8d, 0xae, 0x00, 0x05, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x05, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x22, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x30, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x31, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x32, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x33, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x34, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x00, 0x36, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x60, 0x03, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x0e, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x23, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x25, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x26, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x30, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x32, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x34, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x35, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0x80, 0x36, 0x00, 0x00],
  [0x49, 0x8d, 0xb6, 0xd4, 0x01, 0x00, 0x00],
  [0x49, 0x8d, 0xbc, 0x06, 0x80, 0x27, 0x00, 0x00],
  [0x49, 0x8d, 0xbc, 0xbe, 0x00, 0x20, 0x00, 0x00],
  [0x49, 0x8d, 0xbc, 0xfb, 0x00, 0xf8, 0xf7, 0xf7],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x04],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x10],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x1f],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x20],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x21],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x23],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x00, 0x37],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x26, 0x00],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x30, 0x00],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x40, 0x00],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x40, 0x01],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x40, 0x02],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x40, 0x03],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x58, 0x03],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x60, 0x03],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0x80, 0x10],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0xa0, 0x10],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0xc0, 0x10],
  [0x49, 0x8d, 0xbe, 0x00, 0x00, 0xc0, 0x11],
  [0x49, 0x8d, 0xbe, 0x00, 0x2a, 0x00, 0x00],
  [0x49, 0x8d, 0xbe, 0x00, 0x80, 0x2a, 0x00],
  [0x49, 0x8d, 0xbe, 0x00, 0x80, 0x2b, 0x00],
  [0x49, 0x8d, 0xbe, 0x40, 0x00, 0x25, 0x00],
  [0x49, 0x8d, 0xbe, 0x40, 0x10, 0x79, 0x03],
  [0x49, 0x8d, 0xbe, 0x60, 0x20, 0x00, 0x00],
  [0x49, 0x8d, 0xbe, 0x80, 0x2a, 0x00, 0x00],
  [0x4a, 0x8d, 0x04, 0x98],
  [0x4a, 0x8d, 0x04, 0xa0]]

theorem leaq_m64_r64_4_covered : ∀ bs ∈ leaq_m64_r64_4, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape229 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape229 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape230 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape231 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape232 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape233 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape234 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape235 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape236 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape237 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape238 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape239 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape239 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape240 0xfc, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape241 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape241 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape242 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape243 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape244 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape245 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape246 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape246 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape246 0xfd, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape246 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape247 0x30 0x61 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape248 0x00 0x40 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape249 0x00 0x50 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape249 0x00 0x53 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape249 0x60 0x03 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape249 0x80 0x51 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape250 0x10 0x22 0x5b 0xfe, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape251 0x00 0x00 0x40 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x00 0x00 0x20 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x00 0x00 0x21 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x00 0x00 0x24 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x00 0x05 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x00 0x35 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x00 0x36 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x40 0x21 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x80 0x23 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x80 0x31 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x80 0x33 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x80 0x35 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape252 0x80 0x36 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape253 0x00 0x20 0x21 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape253 0x00 0x20 0x24 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape253 0x00 0x80 0x20 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape254 0x00 0x00 0x80 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape255 0x00 0x00 0x20 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape256 0x00 0x05 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x05 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x22 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x30 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x31 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x32 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x33 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x34 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x00 0x36 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x60 0x03 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x0e 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x23 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x25 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x26 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x30 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x32 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x34 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x35 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0x80 0x36 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape257 0xd4 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape258 0x80 0x27 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape259 0x00 0x20 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape260 0x00 0xf8 0xf7 0xf7, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x1f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x21, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x23, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x00 0x37, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x26 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x30 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x40 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x40 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x40 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x40 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x58 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x60 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0x80 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0xa0 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0xc0 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x00 0xc0 0x11, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x2a 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x80 0x2a 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x00 0x80 0x2b 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x40 0x00 0x25 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x40 0x10 0x79 0x03, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x60 0x20 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape261 0x80 0x2a 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape262, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape263, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_5 : List (List Byte) := [
  [0x4a, 0x8d, 0x04, 0xa3],
  [0x4a, 0x8d, 0x04, 0xa8],
  [0x4a, 0x8d, 0x04, 0xc2],
  [0x4a, 0x8d, 0x0c, 0x8d, 0x0f, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x0c, 0x8d, 0x13, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x0c, 0xa5, 0x00, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x0c, 0xa5, 0x0f, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x0c, 0xa5, 0x5f, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x0c, 0xc8],
  [0x4a, 0x8d, 0x0c, 0xc9],
  [0x4a, 0x8d, 0x0c, 0xd8],
  [0x4a, 0x8d, 0x0c, 0xed, 0x0f, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x14, 0x2b],
  [0x4a, 0x8d, 0x14, 0x92],
  [0x4a, 0x8d, 0x14, 0xa5, 0x00, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x1c, 0xac],
  [0x4a, 0x8d, 0x2c, 0xab],
  [0x4a, 0x8d, 0x34, 0xa3],
  [0x4a, 0x8d, 0x34, 0xa4],
  [0x4a, 0x8d, 0x34, 0xab],
  [0x4a, 0x8d, 0x3c, 0x41],
  [0x4a, 0x8d, 0x3c, 0xa4],
  [0x4a, 0x8d, 0x3c, 0xaa],
  [0x4a, 0x8d, 0x3c, 0xad, 0x00, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x3c, 0xc5, 0x00, 0x00, 0x00, 0x00],
  [0x4a, 0x8d, 0x3c, 0xcf],
  [0x4a, 0x8d, 0x3c, 0xd7],
  [0x4a, 0x8d, 0x3c, 0xe7],
  [0x4a, 0x8d, 0x44, 0x0b, 0x04],
  [0x4a, 0x8d, 0x44, 0x28, 0xff],
  [0x4a, 0x8d, 0x44, 0xa3, 0x08],
  [0x4a, 0x8d, 0x44, 0xa3, 0x10],
  [0x4a, 0x8d, 0x54, 0x12, 0x0e],
  [0x4a, 0x8d, 0x54, 0x12, 0x10],
  [0x4a, 0x8d, 0x54, 0x13, 0x0e],
  [0x4a, 0x8d, 0x54, 0x13, 0x16],
  [0x4a, 0x8d, 0x54, 0x13, 0x34],
  [0x4a, 0x8d, 0x54, 0x13, 0x35],
  [0x4a, 0x8d, 0x54, 0x13, 0x39],
  [0x4a, 0x8d, 0x54, 0x13, 0x3b],
  [0x4a, 0x8d, 0x54, 0x17, 0x08],
  [0x4a, 0x8d, 0x5c, 0x12, 0x11],
  [0x4a, 0x8d, 0x5c, 0x12, 0x29],
  [0x4a, 0x8d, 0x5c, 0x52, 0x1f],
  [0x4a, 0x8d, 0x6c, 0x2c, 0xb0],
  [0x4a, 0x8d, 0x6c, 0xad, 0x00],
  [0x4a, 0x8d, 0x74, 0x2c, 0xb0],
  [0x4a, 0x8d, 0x74, 0xad, 0x00],
  [0x4a, 0x8d, 0x74, 0xad, 0x20],
  [0x4a, 0x8d, 0x74, 0xc6, 0x08],
  [0x4b, 0x8d, 0x04, 0x03],
  [0x4b, 0x8d, 0x04, 0x2c],
  [0x4b, 0x8d, 0x0c, 0x2c],
  [0x4b, 0x8d, 0x0c, 0xac],
  [0x4b, 0x8d, 0x14, 0x2c],
  [0x4b, 0x8d, 0x34, 0x2c],
  [0x4b, 0x8d, 0x34, 0xac],
  [0x4b, 0x8d, 0x3c, 0x2c],
  [0x4b, 0x8d, 0x3c, 0x64],
  [0x4b, 0x8d, 0x3c, 0xac],
  [0x4b, 0x8d, 0x44, 0x6d, 0x00],
  [0x4b, 0x8d, 0x44, 0xaf, 0x10],
  [0x4b, 0x8d, 0x4c, 0x1a, 0x06],
  [0x4b, 0x8d, 0x54, 0x1a, 0x06],
  [0x4b, 0x8d, 0x54, 0x25, 0x00],
  [0x4b, 0x8d, 0x54, 0xa7, 0x10],
  [0x4b, 0x8d, 0x5c, 0xc1, 0x04],
  [0x4b, 0x8d, 0x74, 0x25, 0x00],
  [0x4b, 0x8d, 0x74, 0x8f, 0x10],
  [0x4b, 0x8d, 0x74, 0xa5, 0x00],
  [0x4b, 0x8d, 0x74, 0xa7, 0x10],
  [0x4b, 0x8d, 0x74, 0xaf, 0x10],
  [0x4b, 0x8d, 0x7c, 0xa7, 0x10],
  [0x4b, 0x8d, 0xbc, 0x0b, 0x00, 0xf8, 0xff, 0xf7],
  [0x4c, 0x8d, 0x04, 0x0a],
  [0x4c, 0x8d, 0x04, 0x16],
  [0x4c, 0x8d, 0x04, 0x85, 0x07, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0x04, 0x88],
  [0x4c, 0x8d, 0x04, 0xca],
  [0x4c, 0x8d, 0x05, 0x46, 0x05, 0xfe, 0x0f],
  [0x4c, 0x8d, 0x0c, 0x18],
  [0x4c, 0x8d, 0x0c, 0x3e],
  [0x4c, 0x8d, 0x0c, 0x40],
  [0x4c, 0x8d, 0x0c, 0x8b],
  [0x4c, 0x8d, 0x0c, 0x8e],
  [0x4c, 0x8d, 0x0c, 0xb6],
  [0x4c, 0x8d, 0x0c, 0xc1],
  [0x4c, 0x8d, 0x14, 0x85, 0x00, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0x14, 0x96],
  [0x4c, 0x8d, 0x14, 0xca],
  [0x4c, 0x8d, 0x14, 0xd5, 0x01, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0x1c, 0x37],
  [0x4c, 0x8d, 0x1c, 0x8e],
  [0x4c, 0x8d, 0x1c, 0xc1],
  [0x4c, 0x8d, 0x24, 0x1f],
  [0x4c, 0x8d, 0x24, 0x8e],
  [0x4c, 0x8d, 0x24, 0xc1],
  [0x4c, 0x8d, 0x24, 0xc8],
  [0x4c, 0x8d, 0x24, 0xf8],
  [0x4c, 0x8d, 0x25, 0x4f, 0xa1, 0xfe, 0x0f]]

theorem leaq_m64_r64_5_covered : ∀ bs ∈ leaq_m64_r64_5, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape264, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape265, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape266, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape267 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape267 0x13 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape268 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape268 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape268 0x5f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape269, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape270, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape271, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape272 0x0f 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape273, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape274, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape275 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape276, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape277, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape278, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape279, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape280, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape281, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape282, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape283, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape284 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape285 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape286, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape287, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape288, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape289 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape290 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape291 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape291 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape292 0x0e, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape292 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape293 0x0e, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape293 0x16, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape293 0x34, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape293 0x35, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape293 0x39, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape293 0x3b, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape294 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape295 0x11, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape295 0x29, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape296 0x1f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape297 0xb0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape298 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape299 0xb0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape300 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape300 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape301 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape302, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape303, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape304, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape305, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape306, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape307, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape308, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape309, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape310, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape311, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape312 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape313 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape314 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape315 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape316 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape317 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape318 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape319 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape320 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape321 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape322 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape323 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape324 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape325 0x00 0xf8 0xff 0xf7, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape326, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape327, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape328 0x07 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape329, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape330, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape331 0x46 0x05 0xfe 0x0f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape332, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape333, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape334, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape335, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape336, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape337, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape338, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape339 0x00 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape340, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape341, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape342 0x01 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape343, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape344, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape345, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape346, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape347, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape348, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape349, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape350, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape351 0x4f 0xa1 0xfe 0x0f, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_6 : List (List Byte) := [
  [0x4c, 0x8d, 0x2c, 0xca],
  [0x4c, 0x8d, 0x2c, 0xf8],
  [0x4c, 0x8d, 0x35, 0x1c, 0x0e, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0x2c, 0x0f, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0x44, 0x0e, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0x57, 0x0e, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0x85, 0x0d, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0xb0, 0x0d, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0xcc, 0x0d, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0xcd, 0x0d, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0xce, 0x0d, 0x00, 0x00],
  [0x4c, 0x8d, 0x35, 0xd7, 0x0d, 0x00, 0x00],
  [0x4c, 0x8d, 0x40, 0x08],
  [0x4c, 0x8d, 0x41, 0x01],
  [0x4c, 0x8d, 0x41, 0x04],
  [0x4c, 0x8d, 0x42, 0xff],
  [0x4c, 0x8d, 0x44, 0x24, 0x20],
  [0x4c, 0x8d, 0x44, 0x24, 0xe0],
  [0x4c, 0x8d, 0x44, 0x24, 0xf0],
  [0x4c, 0x8d, 0x44, 0x24, 0xf8],
  [0x4c, 0x8d, 0x45, 0x00],
  [0x4c, 0x8d, 0x47, 0x02],
  [0x4c, 0x8d, 0x47, 0x08],
  [0x4c, 0x8d, 0x48, 0x01],
  [0x4c, 0x8d, 0x48, 0x30],
  [0x4c, 0x8d, 0x49, 0x01],
  [0x4c, 0x8d, 0x49, 0x06],
  [0x4c, 0x8d, 0x4b, 0x01],
  [0x4c, 0x8d, 0x4d, 0x38],
  [0x4c, 0x8d, 0x51, 0x02],
  [0x4c, 0x8d, 0x54, 0x03, 0x04],
  [0x4c, 0x8d, 0x54, 0x0e, 0xff],
  [0x4c, 0x8d, 0x54, 0xc5, 0x00],
  [0x4c, 0x8d, 0x56, 0x02],
  [0x4c, 0x8d, 0x56, 0xff],
  [0x4c, 0x8d, 0x59, 0x08],
  [0x4c, 0x8d, 0x5c, 0x37, 0xf8],
  [0x4c, 0x8d, 0x5c, 0x8e, 0xfc],
  [0x4c, 0x8d, 0x5e, 0xfd],
  [0x4c, 0x8d, 0x5f, 0x01],
  [0x4c, 0x8d, 0x60, 0x01],
  [0x4c, 0x8d, 0x60, 0x08],
  [0x4c, 0x8d, 0x63, 0x08],
  [0x4c, 0x8d, 0x64, 0x05, 0x00],
  [0x4c, 0x8d, 0x64, 0x08, 0x08],
  [0x4c, 0x8d, 0x64, 0x24, 0x08],
  [0x4c, 0x8d, 0x64, 0xc5, 0x00],
  [0x4c, 0x8d, 0x65, 0x48],
  [0x4c, 0x8d, 0x68, 0x08],
  [0x4c, 0x8d, 0x6a, 0x02],
  [0x4c, 0x8d, 0x6a, 0x08],
  [0x4c, 0x8d, 0x6b, 0x09],
  [0x4c, 0x8d, 0x6c, 0x08, 0x08],
  [0x4c, 0x8d, 0x6c, 0x15, 0x50],
  [0x4c, 0x8d, 0x6c, 0x24, 0x20],
  [0x4c, 0x8d, 0x6c, 0x24, 0xf8],
  [0x4c, 0x8d, 0x6c, 0xc5, 0x00],
  [0x4c, 0x8d, 0x6d, 0x50],
  [0x4c, 0x8d, 0x84, 0x24, 0x00, 0x10, 0x00, 0x00],
  [0x4c, 0x8d, 0x84, 0x24, 0x60, 0xff, 0xff, 0xff],
  [0x4c, 0x8d, 0x85, 0x80, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0x85, 0x84, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0x8c, 0x24, 0x00, 0x04, 0x00, 0x00],
  [0x4c, 0x8d, 0x8d, 0x80, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0x98, 0x00, 0x00, 0x20, 0x00],
  [0x4c, 0x8d, 0x9c, 0x24, 0x08, 0x01, 0x00, 0x00],
  [0x4c, 0x8d, 0xa4, 0x02, 0x80, 0x00, 0x00, 0x00],
  [0x4c, 0x8d, 0xa4, 0x24, 0x00, 0x04, 0x00, 0x00],
  [0x4c, 0x8d, 0xa4, 0x24, 0x88, 0x01, 0x00, 0x00],
  [0x4c, 0x8d, 0xa5, 0x48, 0x81, 0x00, 0x00],
  [0x4c, 0x8d, 0xa5, 0x80, 0x10, 0x00, 0x00],
  [0x4c, 0x8d, 0xaa, 0x00, 0x00, 0x80, 0x00],
  [0x4c, 0x8d, 0xad, 0x80, 0x10, 0x00, 0x00],
  [0x4d, 0x8d, 0x04, 0x51],
  [0x4d, 0x8d, 0x04, 0x87],
  [0x4d, 0x8d, 0x04, 0xbf],
  [0x4d, 0x8d, 0x04, 0xc8],
  [0x4d, 0x8d, 0x04, 0xf8],
  [0x4d, 0x8d, 0x0c, 0x01],
  [0x4d, 0x8d, 0x0c, 0x50],
  [0x4d, 0x8d, 0x0c, 0x91],
  [0x4d, 0x8d, 0x0c, 0xb7],
  [0x4d, 0x8d, 0x0c, 0xc0],
  [0x4d, 0x8d, 0x0c, 0xc8],
  [0x4d, 0x8d, 0x0c, 0xd0],
  [0x4d, 0x8d, 0x0c, 0xd1],
  [0x4d, 0x8d, 0x14, 0x00],
  [0x4d, 0x8d, 0x14, 0xc0],
  [0x4d, 0x8d, 0x14, 0xc2],
  [0x4d, 0x8d, 0x14, 0xca],
  [0x4d, 0x8d, 0x1a],
  [0x4d, 0x8d, 0x1c, 0x4b],
  [0x4d, 0x8d, 0x1c, 0xc0],
  [0x4d, 0x8d, 0x1c, 0xca],
  [0x4d, 0x8d, 0x24, 0x04],
  [0x4d, 0x8d, 0x45, 0x10],
  [0x4d, 0x8d, 0x48, 0x06],
  [0x4d, 0x8d, 0x49, 0x08],
  [0x4d, 0x8d, 0x49, 0xf0],
  [0x4d, 0x8d, 0x4b, 0x02]]

theorem leaq_m64_r64_6_covered : ∀ bs ∈ leaq_m64_r64_6, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape352, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape353, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0x1c 0x0e 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0x2c 0x0f 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0x44 0x0e 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0x57 0x0e 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0x85 0x0d 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0xb0 0x0d 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0xcc 0x0d 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0xcd 0x0d 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0xce 0x0d 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape354 0xd7 0x0d 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape355 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape356 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape356 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape357 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape358 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape358 0xe0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape358 0xf0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape358 0xf8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape359 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape360 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape360 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape361 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape361 0x30, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape362 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape362 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape363 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape364 0x38, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape365 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape366 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape367 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape368 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape369 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape369 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape370 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape371 0xf8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape372 0xfc, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape373 0xfd, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape374 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape375 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape375 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape376 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape377 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape378 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape379 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape380 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape381 0x48, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape382 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape383 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape383 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape384 0x09, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape385 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape386 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape387 0x20, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape387 0xf8, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape388 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape389 0x50, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape390 0x00 0x10 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape390 0x60 0xff 0xff 0xff, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape391 0x80 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape391 0x84 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape392 0x00 0x04 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape393 0x80 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape394 0x00 0x00 0x20 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape395 0x08 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape396 0x80 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape397 0x00 0x04 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape397 0x88 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape398 0x48 0x81 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape398 0x80 0x10 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape399 0x00 0x00 0x80 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape400 0x80 0x10 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape401, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape402, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape403, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape404, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape405, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape406, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape407, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape408, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape409, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape410, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape411, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape412, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape413, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape414, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape415, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape416, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape417, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape418, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape419, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape420, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape421, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape422, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape423 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape424 0x06, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape425 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape425 0xf0, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape426 0x02, ?_⟩
  exact fun _ h => nomatch h

def leaq_m64_r64_7 : List (List Byte) := [
  [0x4d, 0x8d, 0x4b, 0x04],
  [0x4d, 0x8d, 0x4c, 0x09, 0x02],
  [0x4d, 0x8d, 0x4c, 0x91, 0x08],
  [0x4d, 0x8d, 0x4c, 0xbf, 0x10],
  [0x4d, 0x8d, 0x4c, 0xc0, 0x04],
  [0x4d, 0x8d, 0x50, 0x28],
  [0x4d, 0x8d, 0x52, 0x04],
  [0x4d, 0x8d, 0x54, 0x87, 0x10],
  [0x4d, 0x8d, 0x54, 0x8f, 0x10],
  [0x4d, 0x8d, 0x54, 0x91, 0x04],
  [0x4d, 0x8d, 0x54, 0xc2, 0x08],
  [0x4d, 0x8d, 0x55, 0xfc],
  [0x4d, 0x8d, 0x59, 0x08],
  [0x4d, 0x8d, 0x5a, 0x02],
  [0x4d, 0x8d, 0x5c, 0x87, 0x10],
  [0x4d, 0x8d, 0x60, 0x04],
  [0x4d, 0x8d, 0x64, 0x04, 0x08],
  [0x4d, 0x8d, 0x64, 0x05, 0x00],
  [0x4d, 0x8d, 0x64, 0x84, 0x08],
  [0x4d, 0x8d, 0x64, 0x8f, 0x10],
  [0x4d, 0x8d, 0x64, 0x9f, 0x10],
  [0x4d, 0x8d, 0x64, 0xc4, 0x08],
  [0x4d, 0x8d, 0x65, 0x04],
  [0x4d, 0x8d, 0x68, 0x04],
  [0x4d, 0x8d, 0x6c, 0xcd, 0x00],
  [0x4d, 0x8d, 0x86, 0x00, 0x2a, 0x00, 0x00],
  [0x4d, 0x8d, 0x86, 0x20, 0x02, 0x00, 0x00],
  [0x4d, 0x8d, 0x86, 0xd4, 0x01, 0x00, 0x00],
  [0x4d, 0x8d, 0x86, 0xe8, 0x04, 0x00, 0x00],
  [0x4d, 0x8d, 0x8c, 0xc6, 0x00, 0x80, 0x2b, 0x00],
  [0x4d, 0x8d, 0x91, 0x80, 0x00, 0x00, 0x00],
  [0x4d, 0x8d, 0xae, 0x00, 0x37, 0x00, 0x00],
  [0x4d, 0x8d, 0xae, 0x80, 0x37, 0x00, 0x00],
  [0x4e, 0x8d, 0x04, 0xd8],
  [0x4e, 0x8d, 0x0c, 0x00],
  [0x4e, 0x8d, 0x0c, 0x28],
  [0x4e, 0x8d, 0x0c, 0x46],
  [0x4e, 0x8d, 0x0c, 0x88],
  [0x4e, 0x8d, 0x14, 0x08],
  [0x4e, 0x8d, 0x14, 0x48],
  [0x4e, 0x8d, 0x2c, 0xe0],
  [0x4e, 0x8d, 0x4c, 0xc9, 0x04],
  [0x4e, 0x8d, 0x54, 0xad, 0x00],
  [0x4e, 0x8d, 0x5c, 0x9d, 0x00],
  [0x4f, 0x8d, 0x04, 0x87],
  [0x4f, 0x8d, 0x04, 0xc1],
  [0x4f, 0x8d, 0x04, 0xd0],
  [0x4f, 0x8d, 0x04, 0xd3],
  [0x4f, 0x8d, 0x04, 0xd8],
  [0x4f, 0x8d, 0x0c, 0x02],
  [0x4f, 0x8d, 0x0c, 0x49],
  [0x4f, 0x8d, 0x0c, 0x8f],
  [0x4f, 0x8d, 0x0c, 0xa9],
  [0x4f, 0x8d, 0x0c, 0xc9],
  [0x4f, 0x8d, 0x0c, 0xd0],
  [0x4f, 0x8d, 0x0c, 0xe0],
  [0x4f, 0x8d, 0x14, 0xd0],
  [0x4f, 0x8d, 0x1c, 0x8f],
  [0x4f, 0x8d, 0x1c, 0x9f],
  [0x4f, 0x8d, 0x5c, 0x01, 0x01],
  [0x4f, 0x8d, 0x5c, 0x87, 0x10],
  [0x4f, 0x8d, 0x64, 0xa5, 0x00],
  [0x4f, 0x8d, 0x6c, 0x6d, 0x00],
  [0x4f, 0x8d, 0x84, 0x06, 0x00, 0x00, 0x00, 0x1f],
  [0x4f, 0x8d, 0x8c, 0x0e, 0x00, 0x00, 0x26, 0x00]]

theorem leaq_m64_r64_7_covered : ∀ bs ∈ leaq_m64_r64_7, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape426 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape427 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape428 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape429 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape430 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape431 0x28, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape432 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape433 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape434 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape435 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape436 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape437 0xfc, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape438 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape439 0x02, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape440 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape441 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape442 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape443 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape444 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape445 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape446 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape447 0x08, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape448 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape449 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape450 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape451 0x00 0x2a 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape451 0x20 0x02 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape451 0xd4 0x01 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape451 0xe8 0x04 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape452 0x00 0x80 0x2b 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape453 0x80 0x00 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape454 0x00 0x37 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape454 0x80 0x37 0x00 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape455, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape456, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape457, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape458, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape459, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape460, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape461, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape462, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape463 0x04, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape464 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape465 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape466, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape467, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape468, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape469, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape470, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape471, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape472, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape473, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape474, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape475, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape476, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape477, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape478, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape479, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape480, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape481 0x01, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape482 0x10, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape483 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape484 0x00, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape485 0x00 0x00 0x00 0x1f, ?_⟩
  refine List.forall_mem_cons.2 ⟨leaq_m64_r64_shape486 0x00 0x00 0x26 0x00, ?_⟩
  exact fun _ h => nomatch h

/-- The 765 encodings of the binary, in 487 choices of registers and scale. -/
def leaq_m64_r64_encodings : List (List Byte) := leaq_m64_r64_0 ++ leaq_m64_r64_1 ++ leaq_m64_r64_2 ++ leaq_m64_r64_3 ++ leaq_m64_r64_4 ++ leaq_m64_r64_5 ++ leaq_m64_r64_6 ++ leaq_m64_r64_7

theorem leaq_m64_r64 : ∀ bs ∈ leaq_m64_r64_encodings, BytesCovered bs := by
  intro bs h
  simp only [leaq_m64_r64_encodings, List.mem_append] at h
  rcases h with (((((((h) | h) | h) | h) | h) | h) | h) | h
  · exact leaq_m64_r64_0_covered bs h
  · exact leaq_m64_r64_1_covered bs h
  · exact leaq_m64_r64_2_covered bs h
  · exact leaq_m64_r64_3_covered bs h
  · exact leaq_m64_r64_4_covered bs h
  · exact leaq_m64_r64_5_covered bs h
  · exact leaq_m64_r64_6_covered bs h
  · exact leaq_m64_r64_7_covered bs h

theorem prefetcht0_m8_shape0 : BytesCovered [0x0f, 0x18, 0x0c, 0x01] := by
  decode_all

def prefetcht0_m8_0 : List (List Byte) := [
  [0x0f, 0x18, 0x0c, 0x01]]

theorem prefetcht0_m8_0_covered : ∀ bs ∈ prefetcht0_m8_0, BytesCovered bs := by
  refine List.forall_mem_cons.2 ⟨prefetcht0_m8_shape0, ?_⟩
  exact fun _ h => nomatch h

/-- The 1 encodings of the binary, in 1 choices of registers and scale. -/
def prefetcht0_m8_encodings : List (List Byte) := prefetcht0_m8_0

theorem prefetcht0_m8 : ∀ bs ∈ prefetcht0_m8_encodings, BytesCovered bs := by
  intro bs h
  exact prefetcht0_m8_0_covered bs h

end XForms
