# Prior art: comparing two formal x86-64 models

Checked 29 December 2026. **[R]** = read in the linked source. **[S]** = seen only in a search summary. **[I]** = our inference. No data set was imported. File sizes and licences come from repository metadata. To see their formats, one Valgrind definition file and a few sample test files were viewed; no copy is kept here.

## 1. How earlier work validated its semantics

| Work | Method | Limits stated, or that matter here |
|---|---|---|
| [K x86-64, PLDI 2019](https://fsl.cs.illinois.edu/publications/dasgupta-park-kasampalis-adve-rosu-2019-pldi.pdf) | Co-simulation on two Intel processors with 7,000+ inputs (6,630 from Strata), plus GCC torture tests. Found errors in the manual, Strata and Stoke [R] | No decoder model. Says fixing undefined results to one chip's behaviour is "problematic". 322 of 996 mnemonics have undefined behaviour [R] |
| [ACL2 x86isa, FMCAD 2014](https://www.cs.utexas.edu/users/hunt/FMCAD/FMCAD14/proceedings/18_goel.pdf) | Per-instruction comparison with the processor through GDB/Pin, "many billions of instructions" [R] | Calls this "test-based assurance" [R]. Kraken later reported bugs in it ([acl2#2122](https://github.com/acl2/acl2/issues/2122), [#2123](https://github.com/acl2/acl2/issues/2123)), so volume did not mean absence [I] |
| [Sail, POPL 2019](https://www.cl.cam.ac.uk/~pes20/sail/sail-popl2019.pdf) | OS boots, Arm's validation suite, measured specification coverage [R] | Its full models are Arm, RISC-V and MIPS; the older x86 fragment had not been ported [R] |
| [sail-x86, 2026](https://arxiv.org/pdf/2611.40606) | About 140,000 tests on each of one AMD and one Intel processor, OS boots. Runs each test twice, unset state all zeros then all ones, to expose missing writes [R] | Undefined bits are not compared. Many instructions have "one or a few fixed inputs". Translated from the manual with an LLM [R] |
| [Strata, PLDI 2016](https://stefanheule.com/papers/pldi16-strata.pdf) | Learns formulas from processor runs, then checks candidates with an SMT solver [R] | Says matching a set of tests gives "little reason to have confidence" for all inputs [R] |
| [PokeEMU, ASPLOS 2012](http://bitblaze.cs.berkeley.edu/papers/pokeemu-asplos12.pdf) | About 610,000 tests from path exploration of one emulator, run on another and on hardware [R] | 32-bit protected mode only. Filters undefined behaviour. Says many differences were out of reach of random tests [R] |
| [MeanDiff, ASE 2017](https://softsec.kaist.ac.kr/~soomink/paper/ase17main-mainp491-p.pdf) | Symbolic equivalence of three binary lifters, 24 bugs [R] | Misses a bug that both sides share. Example: a random 32-bit value hits a given bad `bsf` input with chance 1/2^32 [R] |
| [libLISA, OOPSLA 2024](https://www.ssrg.ece.vt.edu/papers/oopsla24.pdf) | Learns semantics from five processors, undefined results included [R] | Each model describes one processor [R] |
| [KrakenSDM](https://github.com/AeneasVerif/kraken/tree/main/bugfinders/KrakenSDM) (merged 23 Dec, [PR 306](https://github.com/AeneasVerif/kraken/pull/306)) | Lean theorem `kraken_matches_sdm`: sound and complete against Intel's machine-readable spec, plus fuzzing and hardware runs [R] | Mostly AI-written, not reviewed line by line. [Vacuous outside its scope; `prefetch` and locked forms unmapped](https://github.com/AeneasVerif/kraken/blob/main/bugfinders/KrakenSDM/GAPS.md) [R]. So it says nothing about Doppio's `prefetcht0` |
| [Kraken against x86isa](https://github.com/scaraven/kraken-x86acl2-refinement) | Lean refinement theorem through Sail, with a frame condition [R] | Trusts the translation. Does not study where Kraken is stricter. No licence file found [R] |
| [Doppio form tests](https://github.com/leanprover/doppio/tree/main/checker/forms) (local copy) | Random programs, processor against Kraken, with planted errors [R] | One processor. Undefined flags, `%rip` operands, faulting division, `bsr` of zero and stray writes are not covered [R] |

We found no published reviews; the table gives authors' own limits and later authors' criticism.

**Warning about versions.** KrakenSDM merged after Doppio's Kraken commit `f354d1e3` and is absent from our copy. `main` is 82 commits ahead and changes `Semantics.lean` [R]. The theorem may not be quoted for `f354d1e3` until it builds there [I].

## 2. Test sets

**Usable**

| Set | 64-bit integer cases? | Format and size | Licence |
|---|---|---|---|
| [Valgrind `insn_basic.def`](https://sourceware.org/git/?p=valgrind.git;a=blob;f=none/tests/amd64/insn_basic.def;hb=HEAD) | **Yes**, e.g. `adcq` on r64/m64/imm with expected results [R] | Text, 1,391 lines, 214 mnemonics. One or a few values per form [R] | [GPL-3](https://sourceware.org/git/?p=valgrind.git;a=blob;f=README;hb=HEAD) [R] |
| [FEX `unittests/ASM`](https://github.com/FEX-Emu/FEX/tree/main/unittests/ASM) | **Yes**, among much vector and x87 code [R] | 2,309 `.asm` files, expected registers as JSON in each [R]. Multi-instruction, so must be split or run through [I] | MIT [R] |
| [sail-x86 `kvm/`](https://github.com/shina-lab/sail-x86/tree/main/kvm) | **Yes**, e.g. `imul r9,rcx,-1` in `kvm-tests-alu.cpp` [R] | C++ tables of bytes and input state; the processor supplies the answer [R] | MIT [R] |
| [Kraken `Test/asm` and `fuzz_x64.py`](https://github.com/AeneasVerif/kraken/tree/main/Kraken/X64/Test) | **Yes** [R] | About 150 entries locally, plus a seeded generator [R]. Kraken was developed against it, so it is not independent [I] | MIT [R] |
| [K single-instruction tests](https://github.com/kframework/X86-64-semantics/tree/master/tests/single-instruction-tests) | **Yes** [R] | About 120 assembly programs [R] | NCSA [R] |
| [libLISA results](https://doi.org/10.5281/zenodo.13380062) | **Yes** [R]; semantics, not test vectors | 1.9 GB archive [R] | AGPL-3.0-or-later [R] |

**Do not fit, or not cleanly**

- [SingleStepTests](https://github.com/SingleStepTests): its x86 sets are 8088, 8086, V20, V30, 80186, 80286 and [80386](https://github.com/SingleStepTests/80386) (real mode so far). **No x86-64 set found** [R].
- [test386.asm](https://github.com/barotto/test386.asm): an 80386-era tester, GPL-3.0 [R for licence, I for scope].
- PokeEMU: 32-bit only [R]; no public repository found under the two names tried.
- [Strata `testcases.tc`](https://github.com/StanfordPL/strata-data/tree/master/data-regs): 24 MB, the source of most K inputs, but **the data repository has no licence** [R]. Ask the authors before redistributing.
- [QEMU `test-i386.c`](https://gitlab.com/qemu-project/qemu/-/blob/master/tests/tcg/i386/test-i386.c): has x86-64 branches, GPL-2+, but needs a reference run [R].
- [SiliFuzz](https://github.com/google/silifuzz): a tool for finding faulty chips, Apache-2.0. The README describes how to make a corpus; we found no ready one [R].

**Recommendation.** Import Valgrind's file as an optional, separately licensed download, and sail-x86's ALU inputs. Convert them to bytes plus state by script. Keep them in their own column: they show that we did not choose every case, not that coverage is complete.

## 3. The right design

**Words.** *Proof*: a Lean theorem over all states in a stated domain, with its axioms listed. *Exhaustive check*: every member of a stated finite space. *Evidence*: a sample. *Refutation*: one replayable case. A refutation of agreement does not say which model is wrong [I].

**Direction.** Doppio needs `Rattle(s) ⊆ Kraken(s)` for each state. Equality is a separate, weaker-priority question. Compare whole outcomes as sets, not flag by flag, or correlated flags are lost. Masking undefined flags, as most work above does, would hide the case that matters: Rattle leaves a flag free and Kraken fixes it. `RULES.md` already does this correctly [I].

**Prove first, sample second.** Both models are in Lean, so per-form inclusion theorems are feasible. Precedents: [libssz](https://github.com/lambdaclass/libssz/pull/50) proves six instruction models equal to Kraken's for every input and planted 17 bugs; [rind](https://github.com/kixel-ai/rind/pull/2533) does the same for four instructions against Rattle [R]. Expect reviewers to ask why a provable form was only sampled [I].

**Profiles.** Rattle's `manual` profile is its widest; `measured` narrows it to tested chips ([CLAIM.md](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/docs/CLAIM.md)) [R]. Report both vendors under `manual`, and for each hole say whether any measured chip shows it.

**Sample size.** With 0 differences in n cases, the exact one-sided 95% bound on the failure rate is `1 - 0.05^(1/n)`, about 3/n ([rule of three](https://en.wikipedia.org/wiki/Rule_of_three_(statistics))) [S]. Our arithmetic:

| n per pair | one pair | all 340 pairs at once (Bonferroni) |
|---|---|---|
| 1,000 | 0.30% | 0.88% |
| 10,000 | 0.030% | 0.088% |

It assumes independent draws from one fixed generator, a correct comparison, and no change after looking. It bounds the rate **under that generator**, not over all 2^64 values or real programs. Edge cases chosen by hand, repeated cases and `not-compared` cases do not count in n [I]. A bug at one 64-bit value is invisible at any feasible n, which is why proofs, boundary values and branch coverage of both models matter more than n.

**Wording to use:** "0 differences in N compared cases (M not compared) from generator G, seed S; 95% bound 3/N per form under G. This is not a proof."

**Mutation testing.** H3 mostly flips outputs. That tests the comparator, not the generator. Add errors inside a copy of the semantics that fire on rare inputs, for example shift count zero, `bsr` of zero, or carry-in with an all-ones operand, and report the survivors. Use real past bugs too: sail-x86 found that a [zero-count 32-bit shift must still clear the upper half](https://arxiv.org/pdf/2611.40606), and [Kraken #302](https://github.com/AeneasVerif/kraken/issues/302) concerns CF on narrow shifts [R].

**Preregistration.** It means a time-stamped, read-only plan in a public registry before data collection ([COS](https://www.cos.io/initiatives/prereg), [OSF](https://help.osf.io/article/330-welcome-to-registrations)) [R]. A local hash (`notes/LOCK.sha256`) proves nothing to outsiders about *when*. Publish the hash or register the files before the full run, or call it "locked locally" and not "preregistered" [I].

### Independence of the two models: partial at best

| Source | Kraken | Rattle | Shared? |
|---|---|---|---|
| Intel SDM | Changes must be [checked against it by two maintainers](https://github.com/AeneasVerif/kraken/blob/main/CONTRIBUTING.md) [R] | States that it follows Intel's SDM and AMD's APM [R] | **Yes** |
| Intel XED | No XED data found in `f354d1e3` [R]. Tested under Intel SDE [R], which is [built on XED](https://www.intel.com/content/www/us/en/developer/articles/tool/software-development-emulator.html) [S] | Decode and encode maps are ["Modified from the data files of Intel XED"](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/third_party/xed) [R] | **Indirect**, decoding only [I] |
| Processors | Fuzzed natively [R] | Tuned to chip tests that are [not in the repository](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/docs/CLAIM.md) [R] | Same kind of evidence |
| Code | Hand-written, says its README [R] | README reports red-teaming by Claude and does not say who wrote the definitions [R] | No shared code or cross-reference found [R] |

- We found no sign that either was derived from the other. But both read the same manual, so **a shared misreading of the SDM gives perfect agreement** [I].
- Independently written programs do fail together more often than chance: Knight and Leveson, [27 versions, one million tests](https://dspace.mit.edu/server/api/core/bitstreams/1331578f-65c1-4665-a0be-1bc3cdc001d5/content) [S].
- KrakenSDM is not a third independent source: Intel's site [combines SDM and XED data](https://github.com/intel/SDM) [R].
- H2 compares Doppio's decoder, not Kraken's, with Rattle's XED-derived one. Doppio's was tested against GNU as [R], so H2 has better independence than the semantic comparison [I].
- The best tie-breakers are processors from both vendors, then libLISA, which is learned from chips and not from the manual.
- Disclose that this harness was written with Claude, whose maker also publishes Rattle [I].

## 4. ACM badge checklist

Definitions: [ACM policy v1.1](https://www.acm.org/publications/policies/artifact-review-and-badging-current), read through a [2 December 2026 archive copy](http://web.archive.org/web/20261202234424/https://www.acm.org/publications/policies/artifact-review-and-badging-current) [R]. The items are our reading [I]. Badges are awarded by a venue; never claim one ourselves.

- **Available** (archival repository, DOI)
  - [ ] Zenodo or similar deposit; a Git repository alone is weak
  - [ ] Sources of both models at pinned commits, or fetch scripts with hashes
  - [ ] Licences: Kraken MIT; Rattle and Doppio Apache-2.0; the XED notice; GPL test files kept apart
- **Functional** (documented, consistent, complete, exercisable, with evidence of validation)
  - [ ] Inventory of files, and a table from each claim to its command, raw file and expected output
  - [ ] `reproduce.sh` tested on a clean x86-64 Linux machine, with a short smoke run and stated time, memory and disk
  - [ ] Raw records, seeds, planted-error results, `not-compared` list, failed runs, axiom listing
  - [ ] No home paths, user names or private tools
- **Reusable** (well beyond Functional; built for reuse)
  - [ ] One command for a user's own bytes and state, showing both answer sets
  - [ ] Record format documented; how to add a form or a third model; continuous integration
- **Results Reproduced** (another team, using our artifact)
  - [ ] Cannot be earned by us. Invite an outside team, state the allowed tolerance (none for counts at a fixed seed), and publish their log
- **Results Replicated** needs an outside team without our artifact

## 5. Has anyone published Kraken against Rattle?

**Not found, as of 29 December 2026.** Close work exists, so do not claim "first" without this context:

- Doppio's authors [announce this exact comparison as planned](https://leanprover.github.io/doppio/), in almost the wording of our brief [R]. They may publish first. **Contact them before release.**
- [rind issue 2482](https://github.com/kixel-ai/rind/issues/2482) and [PR 2533](https://github.com/kixel-ai/rind/pull/2533): rind's model against Rattle for four vector instructions that Kraken lacks. [PR 2366](https://github.com/kixel-ai/rind/pull/2366): rind against Kraken. Not Kraken against Rattle [R].
- [x86-model-difffuzz](https://github.com/kaito-zero/x86-model-difffuzz) (MIT): Rattle against an Emerald Rapids processor, about 4,500 instructions, no difference beyond documented ones [R].

Looked in: GitHub code, issue, pull request and repository search; issues of the Kraken, Rattle and Doppio repositories; general web search, including for Lean Zulip threads. Not searched: Zulip's own search, private work, non-English sources. GitHub code search is incomplete.

## 6. Changes to make to the plan

1. **Prove inclusion per form where possible,** and keep sampling for the rest and as a check on the adapters.
2. **Ask real processors about every difference,** and a sample of agreements, on Intel and AMD. Agreement of the models alone cannot expose a shared misreading.
3. **Raise `main` to 10,000 random cases per pair,** report the all-pairs bound, and leave hand-picked cases out of n.
4. **Strengthen H3** with rare-input errors inside a copy of the semantics, and with real past bugs.
5. **Fix the claims before release:** publish the lock before the full run, state partial independence, cite KrakenSDM with its version limit, and contact Doppio's authors.

Changes 3 and 4 alter locked files, so they belong in `notes/RULE-CHANGES.md`.
