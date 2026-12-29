# What the proofs found

From `proofs/forms`, which proves for all states that Kraken allows every outcome of Rattle. In the 102 forms without a
memory operand and the 3 forms that only compute an address, the models differ in two ways. Both are theorems in
`proofs/forms/Differences.lean`. `Covers` leaves both out by its hypothesis `Inside`.

## P1. `bsrl` with a zero source, Intel's manual profile

- **State (VERIFIED):** bytes `0f bd c3` (`bsr eax, ebx`), `rbx = 0`, `rax = 0xffffffffffffffff`. Rattle allows bits 32 to 63 of `rax` to become 0. Kraken keeps all 64 bits of `rax`. Theorem `bsrl_not_covered`.
- **In general (VERIFIED):** the same for any registers, any length, any processor, any profile that admits the choice, and every state in which the source is zero and the upper half of the destination is not. Theorem `bsrl_zero_differs`.
- **Kraken:** `X64/Semantics.lean:797-802`. `if zf then s` leaves the register as it is.
- **Rattle:** `X86/Insn/General/BitOps.lean:50-54` writes the old 32-bit value back if the choice `zeroScanClearsUpperHalf` is shown, and a 32-bit write clears the upper half. `Config/Choice.lean:347-348` gives the source as Intel SDM 2A, BSF, note 1. We have not read the manual page ourselves.
- **Which vendor (VERIFIED):** Intel's manual profile admits it, AMD's does not (`intel_may_clear`, `amd_never_clears`).
- **On chips:** Rattle's table says that none of its listed Intel chips does this (`Chip/Standing.lean:226`, `neverOn := intelChips`).
- **What is proved about `bsr`:** 64-bit `bsr` with any source, 32-bit `bsr` with a source that is not zero, and 32-bit `bsr` with a zero source under a profile that does not admit the choice, such as AMD's. Under Intel's manual profile a 32-bit zero source is left out whole, also Rattle's path that keeps the destination.
- **Not new:** this is F1 of `FINDINGS.md`, which names the entry in Kraken's own issue list.

## P2. A near jump to an address that is not canonical

- **State (VERIFIED):** every state of 64-bit code in which `rip` after the instruction plus the distance is not canonical. Rattle allows a fault at the jump. Kraken goes on to the address. Theorem `jmp_noncanonical_differs`, for `jmp`, any profile and any processor.
- **For the conditional jumps (INFERRED):** the taken jump runs the same Rattle function `jumpTo` and Doppio's `step` has no check. We did not state it as a theorem.
- **Rattle:** `X86/Sem/Stack.lean:64-71` checks the target before it moves `rip`; `canonical` is in `X86/Sem/Segmentation.lean:26`.
- **Kraken:** `X64/Semantics.lean:862-864` for `jmp`. Doppio runs the conditional jumps itself, `Doppio/Headline/Process.lean:82`.
- **What it means:** RULES.md section 6 put these states in the stratum `noncanonical`, outside H1, before the proofs. After such a jump Doppio's `step` finds no code there and stops.

## What is not a difference

These looked as if they could be, and the proofs settle them: parity (Kraken and Rattle compute it in different ways),
the adjust carry and the overflow of `adc` and `sbb` with a carry in, flags of shifts by 0 and by 1, OF after longer shifts,
the flags of `mul`, `imul` and `div`, the quotient that does not fit, and the upper half after a 32-bit `cmov` whose
condition is false.
