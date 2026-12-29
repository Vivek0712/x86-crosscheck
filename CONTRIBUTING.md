# Contributing

The most useful contribution is a case where this work is wrong: an instruction and a starting state for which the reported result does not hold. Use the counterexample form.

- `RULES.md`, `HYPOTHESES.md` and `harness/Common.lean` are frozen; their hashes are in `notes/LOCK.sha256`. `notes/RULE-CHANGES.md` only grows; its history is in git. Propose changes in `notes/RULE-CHANGES.md`, with a reason and whether results existed at the time.
- Every number in the documentation needs a script and raw data.
- Theorems may use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), so no `sorry`, `native_decide` or `bv_decide`.
- A case that did not run is "not compared", never "same".
- Changes go through a pull request.
