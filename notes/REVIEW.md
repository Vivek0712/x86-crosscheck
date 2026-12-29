# Independent review

29 December 2026. The reviewer wrote none of the work. Reviewed: commit 5e10722. The README, `cpu/README.md` and `notes/RULE-CHANGES.md` were read again at c072b77 and 2e029fc, which already fix several wording problems. The reviewer is also an AI agent (Claude), so this is a second reading and not outside peer review.

Labels: VERIFIED (a check was run or a proof compiled here), OBSERVED (seen in recorded results or read in source), INFERRED, HYPOTHESIS.

## Verdicts

| | Claim | Verdict |
|---|---|---|
| 1 | 102 forms: Kraken covers Rattle | holds with changes: 14 of the 102 leave out some states |
| 2 | H1 fails for one form only | holds with changes: 69 of 340 pairs are undecided, two strata are outside H1 |
| 3 | `bsrl` of zero cannot happen in Doppio | holds (binary by hand, proof by reading; Doppio's proof was not rebuilt) |
| 4 | The decoders agree on 62,626 instructions | holds, and a third decoder agrees |
| 5 | 77 of 77 planted errors caught by the union | holds with changes: 30 of the 77 are very easy to catch |
| 6 | The `bsrl` finding against the manuals | holds with changes: quotes are second-hand, processors are not named |
| 7 | Kraken issue 375 | one partial miss (`bsrq` of zero), one item the method cannot see (KB-27) |
| 8 | Wording | five items to fix before release |

## BLOCKING (fix before release)

- **B1. README, evidence table.** "Kraken covers Rattle for *every* input to that form" is false for 14 of the 102 forms. Accept: "for every input to that form, apart from the listed exceptions".
- **B2. README, evidence table and chip bullet.** "The same cases on Intel and AMD processors" is not exact. OBSERVED in `results/processor/amd/by-stratum.csv`: the 168,320 judged cases contain no `shape` and no `noncanonical` case, and 756 more were not run. So the chips say nothing about the undecided pairs. Accept: "168,320 seeded cases on one Intel and one AMD processor, without torn accesses or invalid addresses."
- **B3. `bsrq` of zero is a shared blind spot and is not mentioned.** Older Intel text leaves the destination undefined at every width, and issue 375's own example is 64-bit. Both models keep the destination, so the comparison reports "same". See claims 6 and 7. This is a real example of a shared reading and belongs beside the "partly independent" statement.
- **B4. The Intel processor results cannot be checked.** 2e029fc ships tables and checksums for AMD, but only `summary.json` for Intel, and raw records for neither. Intel is the side that matters for `bsrl`. Ship at least the same tables for Intel.
- **B5. Finish the to-do in `notes/FINDINGS.md`** (compare issue 375 with every finding) before calling anything new. The table under claim 7 can be used.

Already fixed at c072b77: H1 is shown as refuted with 69 pairs undecided, H3 as refuted as written, the results are marked preliminary, the use of Claude and Anthropic's link to Rattle are disclosed, and the processor page no longer says untested.

## Claim 1. The 102 forms

**Holds with changes.**

What was tried, and failed to break it:

- VERIFIED: four false statements of my own are refuted in Lean: wrong register, wrong width, wrong condition, forgotten borrow (`review/FalseVariants.lean`). A fifth shows that a Kraken with one undefined flag fixed would not pass, so undefined flags are really treated as sets.
- VERIFIED: a wrong pairing cannot hide in the theorems from bytes. Both decoders are functions of the bytes, so the pair is forced (`pairing_forced`). `conv` need not be trusted there.
- All six theorems rest only on `propext`, `Classical.choice`, `Quot.sound`.
- NOT FINISHED: a sixth false statement (a jump one byte short) ran out of proof time. It is neither refuted nor proved. The larger numerical checks below do catch wrong jump distances.
- VERIFIED: `harness/DoppioDecode.lean` is byte-identical to Doppio's `Doppio/Bytes/Decode.lean`. OBSERVED: Doppio's `File.fetch` calls that function.
- OBSERVED: not vacuous. `States.lean` gives a related state for every Rattle state and a concrete 64-bit one, and `Covers` also demands that Rattle allows at least one end.
- OBSERVED: all of Rattle's requests are answered at least as widely as the profile admits. Requests that are not choices may get any answer, which only makes the theorem stronger.
- OBSERVED: the recorded cloud build passed with 1,027 theorems and the same three axioms.

Weaker than it sounds:

- **14 forms have an exception.** 13 jump forms leave out non-canonical targets. `bsrl` leaves out every zero source under a profile that may clear the upper half, even when that half is already zero. 88 forms have none.
- One direction only, and only in 64-bit code with no ENDBR pending.
- The statement is about `Instr.run`, not Rattle's full cycle. It drops fetching, page faults on code, breakpoints, single step, and the reset of the resume flag and interrupt shadow. The README of the proofs names the first ones but not the last two (minor).

Accept: "For 102 of Doppio's 171 instruction forms, those without a memory operand, we proved in Lean that Kraken allows every outcome Rattle allows. Two kinds of state are left out: jumps to non-canonical addresses, and `bsrl` of zero under Intel's rules."

## Claim 2. H1

**Holds with changes.** No fault that hides a difference was found in the adapters.

Own cases (`review/own_cases.py`): 1,304 encodings written as assembly and encoded by clang, not by this project. They stress overlapping operands, high-byte registers, shift counts 0, 32, 64 and 255, operands across pages, a stack pointer inside the operand, and values near powers of two. 32,925 cases, each under two vendors. VERIFIED:

| Result | Default | Memory shape choices freed |
|---|---|---|
| same | 65,453 | 61,038 |
| Kraken allows more | 256 | 256 |
| Rattle allows more | 0 | 0 |
| conflict | 91 | 91 |
| not compared | 50 | 4,465 |

- Of the 91 conflicts, 23 are `bsrl` of zero on Intel. The other 68 all have an instruction pointer that was already non-canonical, which my generator produced by accident and which is outside H1.
- The 50 not compared in the default run are `48 91`, a short `xchg` that Doppio's decoder does not accept.
- 252 of the 256 are Intel flag values after `bsr`. 4 are a conditional move from an unmapped page, where Kraken may refuse for more reasons.
- So the reviewer's cases found the same single hole and no other.

What the comparison cannot see, or does not decide:

- 69 of 340 pairs, over 35 forms, are undecided by the project's own 1% rule. The records not compared number 3,540, all unaligned accesses in stratum `shape`.
- Outside `shape`, several of Rattle's choices about torn or repeated accesses are fixed to "no". This is disclosed.
- The state left behind by a faulting instruction is not compared. 33,792 of the "same" results are cases where both sides fault.
- Page fault, stack fault and general protection are one class.
- Not reached: DF set, alignment check, single step, segment bases, CET, protection keys, APX. One feature set (x86-64-v3) only. `popq` at the very top of user space is never made by the sweep.
- `rights` and `noncanonical` hold 74 cases where Rattle allows more and about 23,600 conflicts. They were placed outside H1 beforehand and must stay visible.
- The preliminary sweep used 1,000 random main cases for each pair, below the 10,000 of rule C1, and `--fast`.

Accept: "In the preliminary run, one form refutes H1: `bsrl` of zero under Intel's rules. 69 of 340 form and vendor pairs are undecided. In the rest we found no outcome that Rattle allows and Kraken forbids. Writes to read-only pages and non-canonical addresses differ and are reported apart."

## Claim 3. `bsrl` of zero in Doppio

**Holds.**

- VERIFIED on the decoded binary (`review/bsr_sites.py`): there are exactly 4 `bsrl`, all `0f bd ca` (`bsrl %edx,%ecx`), at 0x2001fa40, 0x2001faba, 0x2001fbc8 and 0x2001fc3a. Each one is reached only in a straight line from an `andl` into `edx` followed by `je`. After the fall-through `edx` is not zero, `testb %al,%al` does not touch it, and `bswapl` keeps a nonzero value nonzero.
- OBSERVED in the proof: the blob proofs use the rule `wpS_bsr_nz`, which demands a nonzero source, and close that demand with `num_nz`.
- The 82 `bsrq`: 71 are nonzero from the instructions just before them (47 after `and; je`, 18 of `max(x, 2^k) - 1`, 2 after `test; je`, 1 more maximum, 1 `or` with a constant, 2 after `and; jne`). The other 11 were read by hand in the proof: 8 in the line parser (`hbit`, proved nonzero), 1 in the level parser (`hnz`), 1 in division (`wpS_bsr_nz`), 1 in power, where the zero case is refuted.
- One rule in Doppio's library, `wpS_bsr`, does have a zero case. VERIFIED by import closure (`review/bsr_rules.py`): `Nat/PowDown.lean` is the only file outside the rule library that can see it and also runs code. There the zero case ends in a contradiction.

**What follows.** Doppio's proof goes through Kraken, where a zero source keeps the destination. INFERRED: no step of the proof relies on that clause, because at every site the source is shown nonzero. If the clause were wrong for some processor, these proofs would still stand. I did not rebuild Doppio or inspect the finished proof term, so this rests on reading the proof scripts.

Accept: "Doppio's program contains four `bsrl` instructions, and at each the source is never zero, so this difference does not affect Doppio."

## Claim 4. Decoders

**Holds.** VERIFIED with a third reader that shares no code with either model: LLVM's disassembler agrees on all 62,626 addresses, lengths, mnemonics, registers, immediates, displacements, jump targets and memory widths (`review/third_decoder.py`). Changing the recorded text in seven ways (register, immediate, displacement, sign, width, target, condition) was reported each time. Displacements or scales of 0 and 1 are not checked by that script. The project's own comparison is structural, not only textual, and caught 200 of 200 planted errors (OBSERVED, not rerun).

Limits: the walk starts at the segment start and follows Doppio's lengths. It speaks of this binary only, not of all byte strings. `48 91` shows that Rattle accepts encodings Doppio rejects, which is harmless.

Accept: "On all 62,626 instructions of Doppio's program, both decoders give the same instruction."

## Claim 5. Planted errors

**Holds with changes.** OBSERVED in the log: own set 76 (misses R15), sweep 76 (misses R17), corners 75 (misses R17 and D06), union 77. The hash of the list of errors matches the lock (VERIFIED).

- 30 of the 77 change the output on almost every case, so any test catches them. 47 are errors inside copies of the models.
- The errors and the case sets come from the same project. R17 is caught by 2 cases only, from the generator written with the errors.
- The runs did not include stratum `shape`, and used fewer cases than the release run.
- The errors do not test for a wrong reading of a model in the adapters.

Accept: "Three case sets each missed one or two of 77 planted errors. Together they caught all 77. We chose the errors ourselves, and 30 of them are easy to catch, so this is not an estimate of what the tests would miss."

## Claim 6. The manuals

**Holds with changes.** I could not open the Intel or AMD manuals themselves (the vendor's site refused, no exact AMD text was found). Everything here is OBSERVED in second-hand sources.

- Older Intel text (a mirror of the SDM, felixcloutier.com/x86/bsr): for a zero source the destination is undefined, at every width.
- Newer Intel text (October 2024, quoted in an LLVM commit message): for a zero source the destination is unmodified, with a footnote that on some older processors a 32-bit operand size may clear the upper 32 bits.
- AMD: a QEMU patch discussion says the destination is unchanged and that several Intel and AMD systems keep all 64 bits. Rattle's notes add that AMD's volumes 1 and 3 disagree with each other.
- The processors are not named. Rattle's own table says that none of the Intel chips its authors measured does it, and the project's Xeon 8488C did not (OBSERVED: `summary.json` for Intel reports no result outside Kraken's set except the 5,200 read-only writes; its per-stratum table is not shipped).

Accept: "Intel's current manual says that some older processors may clear the upper half. It does not name them. No processor we or Rattle's authors measured does it." Do not call it an error in Kraken. Someone must read the current SDM, volume 2A, BSF and BSR, before release.

## Claim 7. Kraken issue 375

Read on 29 December 2026. It is open, and its items are described there as potential and unconfirmed.

| Item | Concerns Doppio's forms? | Detected here? |
|---|---|---|
| KB-17, `bsr` of zero | yes, both widths | **partly.** Found for `bsrl` on Intel. Not for `bsrq`, the issue's own example, because Rattle also keeps the destination |
| KB-27, state changed before a faulting store | yes: shifts, `push`, `add` to memory | **no, and cannot be.** The state at a fault is not compared. It does not matter to Doppio's step, which has no state after a fault (INFERRED) |
| KB-18, `xchg eax, eax` | no, only the 64-bit form occurs | not applicable |
| KB-19, `jrcxz` | no | not applicable |
| KB-25, KB-26, partly mapped or executable accesses | only through Kraken's handling of unmapped memory | no difference under the interpretation Doppio uses |
| KB-20 and the parser, printer and tool items | no, Doppio decodes from bytes | not applicable (INFERRED) |

No item that should have shown up as a difference between the two models was missed. The `bsrq` row is a miss of the method, not of the harness: both models make the same choice.

Accept: "Kraken's issue 375 already lists `bsr` of zero. Our comparison shows it for the 32-bit form only. For the 64-bit form both models make the same choice, so it cannot be seen this way."

## Claim 8. Wording, minor items

- "This is an independent one" can be read as independent models. Accept: "This check is not connected to theirs."
- "102 of 171 forms are proved" should add "those without a memory operand".
- "Both follow Intel's manual" is right as a warning. Add the `bsrq` example.
- "fixed before the main comparison": the lock is a local commit, with no outside timestamp. Say so in the README and not only in the notes.
- "Tables and raw records": the sweep's raw parts are not shipped. Say they can be regenerated from the seed.
- The results card says "98.8% identical". It counts each case once for each vendor, and 33,792 of the identical results are cases where both sides fault. Say so beside the number.
- The card's "Doppio's notes say its program never runs it with zero" can now be stronger, see claim 3.
- H5 "supported": say which run supports each listed class. The "all cases" row holds for the corner cases only.
- `proofs/forms/README.md`: "from the bytes" for `leal`, `leaq`, `prefetcht0` covers only the 526 register choices in the binary. This is said there, and should be repeated where "105" is ever used.
- Doppio's authors announced this comparison. INFERRED: writing to them before release is fair and lowers the risk of a public correction. That needs the owner's decision.

## Reproduce

```sh
export LEAN_BIN=/path/to/lean/bin
review/lean.sh "$PWD/review/FalseVariants.lean"
python3 -I review/bsr_sites.py
python3 -I review/bsr_rules.py /path/to/doppio
python3 -I review/third_decoder.py /path/to/doppio/checker/bin/doppio     # needs LLVM objdump
python3 -I review/own_cases.py 25 > own.jsonl                             # needs clang and LLVM objdump
build/Darwin-arm64/crosscheck --out own.out own.jsonl                     # add --shapes --limit 60 for the second column
python3 -I review/own_table.py own.out
```

## Not checked

The manuals themselves. Doppio's finished proof term. The full proof audit, the planted-error runs and the main sweep were not rerun, only their records and scripts read. `compare/gen_corners.py` was read in part, `compare/corners.py` and `Wp.lean` not. Of the processor results only the summaries and small tables were read.
