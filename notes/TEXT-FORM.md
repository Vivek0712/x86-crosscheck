# Decoded text: details that RULES.md section 8 leaves open

Written by the Kraken-side agent before any comparison ran, so that both adapters print the same way.
It only fills gaps; it changes no rule. If RattleSide.lean must differ, write it here.

- Mnemonics: add or adc sbb and sub xor cmp test mov movsx movzx lea inc dec neg not mul imul div shl shr sar
  push pop xchg bswap bsr call jmp ret prefetcht0, `cmov` + condition, `set` + condition, `j` + condition.
- Width suffix `.8 .16 .32 .64` on all but: `call`, `jmp`, `j<cc>`, `ret`, `prefetcht0`. `movslq` is `movsx.64.32`.
  `push` and `pop` are `.64`. `set<cc>` is `.8`.
- Registers at their operand width: `al cl dl bl spl bpl sil dil r8b`, `ah ch dh bh`, `ax r8w`, `eax r8d`, `rax r8`.
  In an address always the 64-bit names.
- One space after the mnemonic, `, ` between operands.
- Address: `[rax]`, `[rax+8]`, `[rax-8]`, `[rax+rcx*1]`, `[rax+rcx*8-16]`, `[rcx*8+16]`, `[rip+12]`, `[4096]`, `[-4096]`.
  The scale is always printed when there is an index. A zero displacement is left out, except `[0]` when nothing else is there.
- Immediates `0x` + lower-case hex, no leading zeros, reduced to the operand width: `add.64 rax, 0xffffffffffffffff`.
  A shift count is an 8-bit immediate as encoded (not masked): `shl.32 eax, 0x5`. Shift by one is `0x1`. By cl: `shl.32 eax, cl`.
- `push` of an immediate at 64 bits. `imul` with three operands: `imul.64 dst, src, imm`; with two: `imul.64 dst, src`.
- `cmp.w a, b` and `test.w a, b`: r/m operand first for the r/m,reg and r/m,imm encodings, as encoded.
  `test` has no reg,r/m encoding, so its r/m operand always comes first.
- `xchg` between registers: lower register number first. `xchg` with memory: memory first.
- `jne` is `jnz rel=-5`, `jmp rel=16`, `call rel=0`.
