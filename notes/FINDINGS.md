# Findings log

Reviewed on 29 December 2026 (`notes/REVIEW.md`).

## F1. `bsrl` with a zero source, Intel (seen 29 Dec 2026, in hand-made smoke cases)

- **Smallest example (OBSERVED):** bytes `0f bd c3`, `rbx = 0`, `rax = 0xffffffffffffffff`. Kraken allows only an unchanged `rax`. Rattle's Intel profile also allows `rax = 0x00000000ffffffff`.
- **Group:** conflict. Each side allows something the other does not: Rattle the cleared upper half, Kraken more flag values.
- **Sources:** Kraken `X64/Semantics.lean:797-802` keeps the destination. Rattle has the choice `zeroScanClearsUpperHalf` (`Config/Choice.lean:347`), citing Intel SDM 2A, BSF, note 1. The manual: see F3.
- **On chips:** Rattle's table says "never" for every Intel family its authors measured (`Chip/Standing.lean:226`).
- **For Doppio:** its test notes say the program reaches `bsr` only with a source proved not to be zero (`checker/forms/README.md:59`). Checked since, see F3.
- **Not new:** Kraken's issue 375 already lists "KB-17 (bsr dst, 0 deterministically preserves dst instead of undefined)".

- **Our chips (OBSERVED, 29 Dec 2026):** one Intel Xeon 8488C kept the destination, in 2 smoke cases of one state. That is inside both models' sets. It does not show what older chips do.

## F2. A write to a read-only page

- **Smallest example (OBSERVED):** bytes `48 89 06`, `rsi` on a mapped page without write permission. Kraken allows the write. Rattle, one Intel Xeon 8488C and one AMD EPYC 9R14 all give a memory fault.
- **Group:** conflict, stratum `rights`. RULES.md section 6 put this outside H1 before any case ran: Kraken, as Doppio's main theorem uses it, does not model page permissions.
- **For Doppio:** its separate safety theorem says that the program writes only memory it mapped itself and one stack slot. We have not checked that.
- **Cause:** by design.

## F3. What Intel's manual says about F1 (read 29 December 2026)

- **VERIFIED:** Intel SDM volume 2A, order number 253666-093, page 3-109, BSR. The text says that for a zero source the destination is unmodified. Note 1 says that on some older processors a 32-bit operand size may clear the upper 32 bits of a 64-bit destination. No processor is named. BSF has the same text.
- So Rattle's second outcome is documented by Intel, and Kraken does not have it. No processor that we or Rattle's authors measured does it.
- AMD's manual has not been read by us.
- **Doppio is not affected:** its program has four `bsrl`, and at each the source is never zero (`notes/REVIEW.md`, claim 3).

## F4. Kraken's issue 375 against this comparison

Checked item by item in `notes/REVIEW.md`, claim 7. `bsr` of zero (KB-17) is on that list, so F1 is not new. We see it for the 32-bit form only, because for the 64-bit form both models make the same choice. KB-27 (state changed before a faulting store) cannot be seen here, because the state at a fault is not compared. The other x86-64 items do not concern Doppio's forms or make no difference in the way Doppio uses Kraken.

## F5. The release run (OBSERVED, 29 December 2026)

1,826,676 cases, 10,000 random ones for each form, all mapped memory read back, on an m7i.xlarge. In the strata that count for H1: 3,590,040 comparisons, 3,563,780 the same, 22,127 where Kraken allows more, 3,540 not finished, 593 conflicts. All 593 are F1. Without rule C7 no pair would be above the 1% limit any more, although the same 3,540 comparisons are unfinished as in the preliminary run.
Not in this run: `popq` with the stack pointer at the very top of memory (`notes/HARNESS-BUGS.md`).
