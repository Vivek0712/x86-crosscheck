# Problems found in the shared harness

Found by the planted-error work. Nothing here was fixed by its author. No bug was found that makes the harness report a wrong group for the unchanged models.

## B1. `--fast` sees fewer stray writes than RULES.md, section 2, promises

- RULES.md allows a shortcut "if it gives the same answer as the full read-back on a sample of at least 100 cases". It does on the unchanged models: 5,760 cases of `planted/gen.py`, and the sample of 1,912 cases in `results/sweep/run.json`.
- That sample has no stray write in it, so it cannot show whether `--fast` would notice one. Two planted errors do show it (`results/planted/own.tsv` against `own-fast.tsv`, 21,720 cases, the same cases for both):

| Error in the copy of Kraken | Acted | Caught, full read-back | Caught, `--fast` |
|---|---|---|---|
| K12, a 32-bit store writes 8 bytes | 857 | 578 | 193 |
| K19, a store across a page end wraps round | 157 | 120 | 75 |

- Both errors are still caught at least once with `--fast`. All other counts are equal.
- The main sweep used `--fast`. The corner cases used the full read-back. So "all mapped memory is compared for every case" (H5) holds for the corner cases, not for the sweep on Kraken's side.
- Suggestion: run the sweep without `--fast`, or say this next to its numbers.

## B2. An error can hide where the models already differ

- The planted-error score compares groups. If a case is already `conflict`, a further error often leaves it `conflict`. In `results/planted/own-uncaught.csv` this happened 8,501 times out of 354,898, mostly in the strata `rights` and `noncanonical`.
- Two places matter. For `bsrl` and `bsrq` on Intel every case differs already, so a flipped SF is never seen there by group (OK03, OR03). For the 13 direct jumps, the only faulting cases have a target that is not canonical, where Kraken has no fault, so a dropped or wrong fault on Rattle's side is never seen by group (OR08, OR09).
- For real differences the cause tests of `compare/corners.py` look further than the group. They are not part of `run.sh`.

## B3. The stratum `shape` often runs out of its budget

- 3,540 of 33,800 records of `shape` in the sweep are `not-compared`, all with the tag `rattle-budget`. That puts many forms above 1% not compared. The limit is 20,000 leaves.
- With planted errors this stratum is too slow to run, so the planted errors say nothing about it.

## B4. Paths of one machine in files for release

- `harness/build_common.sh`, line 5, and `cpu/local/walk.py`, line 2, name a folder under one user's home.

## B5. Swapping a model needs `KrakenSide.lean` compiled again

- Not a bug, but a trap for the next person. Lean copies parts of `Kraken/X64/Semantics.lean` into the object file of `KrakenSide.lean`. Linking another `Semantics.o` alone leaves the old code in use: 16 planted errors never acted until this was found.

## B6. A gap in the cases of the sweep

- `compare/gen_sweep.py` never makes `popq` with `rsp` = 2^47 - 8 (0 of its 1,656 `popq` cases at full size). R17, an error of that kind that was once in another x86 model (acl2 issue 2123), is therefore not reached by the sweep.
  `compare/gen_corners.py` has three `popq` cases with that `rsp`, but on an unmapped page, so the load faults first and R17 is not reached there either.
- The corner cases also hold no operand with a SIB byte without base (mod 0, base 5) and REX.B set, so D06 is not reached there. The sweep reaches it.
- `planted/gen.py` had a gap of its own: `pushq` of memory addressed from `rsp`, so R15 was not reached. The sweep and the corner cases reach it. The option `--rsp-base` was added after that was seen.
