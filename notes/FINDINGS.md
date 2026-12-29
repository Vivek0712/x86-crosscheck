# Findings log

Kept as findings arrive. Nothing here is final until the review stage has tried to break it.

## F1. `bsrl` with a zero source, Intel (seen 29 Dec 2026, in hand-made smoke cases)

- **Smallest example (OBSERVED):** bytes `0f bd c3`, `rbx = 0`, `rax = 0xffffffffffffffff`. Kraken allows only an unchanged `rax`. Rattle's Intel profile also allows `rax = 0x00000000ffffffff`.
- **Group:** conflict. Each side allows something the other does not: Rattle the cleared upper half, Kraken more flag values.
- **Sources:** Kraken `X64/Semantics.lean:797-802` keeps the destination. Rattle has the choice `zeroScanClearsUpperHalf` (`Config/Choice.lean:347`), citing Intel SDM 2A, BSF, note 1. The manual itself is still to be checked by us.
- **On chips:** Rattle's table says "never" for every Intel family its authors measured (`Chip/Standing.lean:226`).
- **For Doppio:** its test notes say the program reaches `bsr` only with a source proved not to be zero (`checker/forms/README.md:59`). If so this does not touch Doppio's result. Still to be checked by us in the proof.
- **Not new:** Kraken's issue 375 already lists "KB-17 (bsr dst, 0 deterministically preserves dst instead of undefined)".

- **Our chips (OBSERVED, 29 Dec 2026):** one Intel Xeon 8488C kept the destination, in 2 smoke cases of one state. That is inside both models' sets. It does not show what older chips do.

## F2. A write to a read-only page

- **Smallest example (OBSERVED):** bytes `48 89 06`, `rsi` on a mapped page without write permission. Kraken allows the write. Rattle, one Intel Xeon 8488C and one AMD EPYC 9R14 all give a memory fault.
- **Group:** conflict, stratum `rights`. RULES.md section 6 put this outside H1 before any case ran: Kraken, as Doppio's main theorem uses it, does not model page permissions.
- **For Doppio:** its separate safety theorem says that the program writes only memory it mapped itself and one stack slot. We have not checked that.
- **Cause:** by design.

## To do
- Compare Kraken issue 375's x86-64 items with every finding before calling anything new.
