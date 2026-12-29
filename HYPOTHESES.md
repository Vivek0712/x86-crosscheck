# Hypotheses

Locked before any comparison ran. Terms and strata are those of `RULES.md`. A hypothesis is **supported**, **refuted** or **undecided**. Undecided is the answer whenever a minimum number of cases is missed. None can be "proved" by a search.

Sizes, from `notes/FORMS.tsv`: 171 forms with 62,626 uses in the binary. `syscall` (6 uses) is never compared, which leaves 170 forms. Two profiles, Intel and AMD, make 340 form-profile pairs.

## H1. Kraken covers Rattle on every form

- **Metric:** number of cases in `rattle-allows-more` or `conflict`, for each of the 340 pairs, over the strata that count for H1.
- **Supported if:** that number is 0 for all 340 pairs, with at least 1,000 compared `main` cases per pair, at least 200 compared cases per pair in each other stratum that applies, and `not-compared` below 1% per pair.
- **Refuted by:** one such case that passes the checks at the end of RULES section 9.
- **Undecided if:** a minimum is missed for some pair. Name the pairs.
- **Also reported:** H1b, the same without the stratum `bsr-zero`, which Doppio's README says the program never reaches. H1b never replaces H1. The strata `rights` and `noncanonical` go in the same table.
- **For any form with a theorem over all states:** say so and mark it VERIFIED. The rest is OBSERVED.

**Expected before running (HYPOTHESIS, from reading the sources):**

- H1 will be refuted for `bsrl` with source zero under the Intel profile. Kraken keeps all 64 bits of the destination. Rattle's choice `zeroScanClearsUpperHalf` also allows the upper half to be cleared. `Chip/Standing.lean` lists it as never seen on the Intel chips tested.
- `rights` will show `conflict` on forms that write memory. Kraken goes on and Rattle faults.
- Forms with undefined flags may show `kraken-allows-more`, for example `bsr` on Intel.

## H2. The two decoders agree on Doppio's real binary

- **Input:** every instruction of the executable segments of `checker/bin/doppio`, walked from each segment's start with the length Doppio's decoder gives.
- **Metric:** number of addresses where the decoded text or the length differs, or where only one side decodes. Checked under both vendors' dialects.
- **Supported if:** that number is 0, every code byte is covered, and the count of instructions is 62,626, or the difference (such as padding) is explained byte by byte.
- **Refuted by:** one address with a different text or length that is not a fault of a printer. A printer may be corrected only within the adjustments listed in RULES section 8.
- **Undecided if:** the walk stops early.
- **Because printers can hide errors:** 200 wrong decodings are planted (register, width, displacement, immediate, condition, length), and all must be reported.

## H3. Every planted error is caught

- **Planted errors** sit in the harness layer or in a separate copy, never in the model sources. The list is written to `notes/PLANTED.tsv` before the run, with the group expected of each.
- **Minimum list:**
  - for each of the 170 forms, one flipped bit in an output of that form: a register, a changed byte, `rip` or a defined flag;
  - on each side, at least one error of each kind: a wrong register written, upper half not cleared, one flag wrong, an undefined flag treated as defined, an outcome dropped from the set, an outcome added, a byte written to a wrong address, a fault dropped, a fault of the wrong kind, a changed vector register or other frame part, `rip` off by one.
- **Metric:** share of planted errors for which at least one case leaves the group of the unchanged run, in the expected direction.
- **Supported if:** 100%, and running the unchanged code again gives a byte-identical result file.
- **Refuted by:** one planted error that is not caught. An error that cannot change any outcome set is left out only with a proof or an exhaustive check, and is listed.
- **Limit:** this measures the comparison. It does not show that an adapter reads its model correctly.

## H4. Lean 4.37.0 instead of 4.33.1 changed no result

- **Status: PENDING.** Rattle names Lean 4.33.1 in its `lean-toolchain` files. That version is not on this machine, and nothing may be downloaded.
- **Metric:** SHA-256 of the result files (H1, H2) from the same harness, seeds and sources, with Rattle built on each version.
- **Supported if:** all files are byte-identical.
- **Refuted by:** one record with a different group or outcome set.
- **Known now:** on 4.37.0 Rattle's own audit `X86.Proofs.Proved` fails on 331 generated `ctorIdx._impl` helpers (`notes/audit_impl.txt`). That is not evidence for or against H4.
- **Until it runs,** every report says "Rattle built on Lean 4.37.0, not on the version its authors name".

## H5. The search covers cases that Doppio's processor test does not run

Doppio's `checker/forms/README.md`, "Limits", names these. The minimum is per form and profile.

| Not run or not checked by Doppio's test | Here | Minimum of compared cases |
|---|---|---|
| Operands counted from `rip` | `cmpq`, `leaq`, `movq` with `m64,r64`, stratum `rip` | 1,000 |
| A division that faults | `divl`, `divq`, stratum `divide`, both causes | 1,000 for each cause |
| `bsrq`, `bsrl` of zero | stratum `bsr-zero` | 1,000 |
| A write to another place in memory | all mapped memory is compared for every form | all cases |
| Flags the manual leaves undefined | compared as sets for every form that has them | all cases |
| Jumps and calls in the decoder's test | H2 covers every one in the binary | all of them |
| `syscall` | not covered here either | none |

- **Metric:** compared cases per row.
- **Supported if:** every row but `syscall` reaches its minimum.
- **Refuted by:** a row that cannot be compared, for example because a model is stuck there.
- **Not claimed:** that this replaces the processor test. That test ran real hardware. This compares two models.

## Reporting

Report H1 to H5 in this order with status, counts and the script that made them. Report a refuted hypothesis first in any summary.
