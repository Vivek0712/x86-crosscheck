# Changes to the locked rules

RULES.md, HYPOTHESES.md and Common.lean stay as locked (notes/LOCK.sha256). Changes are listed here only.

## Set 1: 29 Dec 2026, 05:35 UTC, before any comparison result existed
Checked at that time: the lock hashes match, and W/results (outside cloud/) and W/compare hold no files.
Reason for all: the methods review in notes/PRIOR-ART.md. Every change is stricter than the locked text.

- **C1 (H1), sample size.** At least 10,000 random `main` cases per pair in the release run (cloud), not 1,000. Local runs may use 1,000 and must be called preliminary. Hand-picked edge cases are counted separately and never in n.
- **C2 (H1), honest bound.** With zero differences in n random cases, report the 95% bound under our generator for one pair (about 3/n) and for all 340 pairs together (ln(340/0.05)/n). At n = 10,000: 0.030% and 0.088%. This says nothing about inputs the generator does not make.
- **C3 (H3), planted errors in the meaning.** Besides flipped outputs, plant at least 12 errors in a separate COPY of the semantics, at least 5 per model, that act only on rare inputs (shift count 0, `bsr` of 0, all-ones with carry in, one operand size, one register), plus at least 3 modelled on real past bugs in x86 models, with a source for each. Never edit src/. Report survivors, how many cases each needed, and why any was missed.
- **C4 (referee).** Every distinct difference, and a seeded sample of agreements for every form, runs on a real Intel and a real AMD processor. Agreement between the models cannot reveal a mistake they share.
- **C5 (wording).** Say "locked locally before results", not "preregistered". Say that independence is partial: both models follow the Intel SDM, and Rattle's decode tables derive from Intel XED.

## Corner cases: changes to compare/gen_corners.py after a first full run (29 Dec 2026)
No locked rule changed. The first run (119,012 cases, not kept) had been looked at when these changes were made. No case was removed because of its result.
- `bsr` of zero and faulting divisions that arose by chance inside other classes were labelled `main`. They now get the strata `bsr-zero` and `divide`, as RULES.md section 6 says. This moved one Intel conflict of `bsrl` out of `main`.
- `movzbq` with ah, ch, dh or bh cannot be encoded; the generator's text was wrong in 4 cases. It now uses the low byte.
- The class `end-of-code` was added. `two-faults` was cut down to divisions with a memory operand and now sets the upper half of the dividend.
- The causes in compare/corners.py were written after seeing the differences, from the two sources. `corners.py check` tests that they do not explain planted wrong answers.

## Broad sweep: a generator change, logged late by the lead (29 Dec 2026)
No locked rule changed. After a small trial stopped with an error, `compare/gen_sweep.py` was changed once, because its grid of edge values could never give `bsr` a source that is not zero. No case was removed because of its result.

## Set 2: 29 Dec 2026, after the preliminary results were seen
- **C6 (H1), full read-back.** The release run reads back all mapped memory for every case, without `--fast`. Reason: planted errors K12 and K19 showed that `--fast` sees fewer stray writes (notes/HARNESS-BUGS.md, B1). Stricter.
- **The 1% limit on not-compared cases stays.** 69 of 340 pairs are above it, all through unaligned accesses in the stratum `shape`. They are reported as undecided, not as supported.

## 29 December 2026, after the preliminary sweep

- **H3 is reported as refuted as written.** Each case set missed one or two of the 77 planted errors, so "100% caught" fails for each set alone. The union catching all 77 is reported beside it and does not change the verdict.
- **C7 (H1), no dilution. Written 2026-12-29T06:59:43Z, while the release run was going and before any of its results were seen.** Ten times more random cases make the share of unfinished cases smaller without finishing one of them. So the 69 pairs above the 1% limit in the preliminary run stay undecided (`results/undecided_preliminary.json`), whatever their share in the release run, unless their unfinished cases are finished. Any new pair above 1% is added. Stricter.
