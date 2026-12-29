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
