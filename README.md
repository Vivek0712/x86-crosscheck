<h1 align="center">x86-crosscheck</h1>

<p align="center"><b>Do two formal models of x86-64 agree on the instructions a verified program depends on?</b></p>

<p align="center">
<img alt="status: results out" src="https://img.shields.io/badge/status-results_out-1a7f37">
<img alt="Lean 4.37.0" src="https://img.shields.io/badge/Lean-4.37.0-0969da">
<a href="LICENSE"><img alt="licence: Apache 2.0" src="https://img.shields.io/badge/licence-Apache_2.0-59636e"></a>
</p>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/overview-dark.svg">
  <img alt="The same instruction and state go into Kraken, Rattle's model and a real processor, and the sets of allowed outcomes are compared" src="docs/img/overview-light.svg">
</picture>

> [!NOTE]
> **Read the article:** [Checking Kraken, the CPU Model in AWS's Doppio, Against Anthropic's Rattle](https://builder.aws.com/content/3O8dj19m9CjNqcSbEAiPeLqUtZ9/checking-kraken-the-cpu-model-in-awss-doppio-against-anthropics-rattle) on AWS Builder Center.
>
> **Results of 29 December 2026.** The full-size run is done and every claim has been through one [adversarial review](notes/REVIEW.md) by a separate AI agent. H4 is still open. Every change to the rules is dated in [notes/RULE-CHANGES.md](notes/RULE-CHANGES.md).

## Results

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/answers-dark.svg">
  <img alt="The results on one card, each with its limit" src="docs/img/answers-light.svg">
</picture>

- **One gap in Kraken, and Doppio never hits it:** `bsrl` with a zero input, under Intel's rules. [Intel's manual](https://cdrdv2.intel.com/v1/dl/getContent/671199) (volume 2A, page 3-109, note 1) says some older processors behave as Rattle allows. Doppio is not affected: its program has four `bsrl`, and [at each the input is never zero](notes/REVIEW.md#claim-3-bsrl-of-zero-in-doppio). Kraken's [issue 375](https://github.com/AeneasVerif/kraken/issues/375) already lists a closely related item.
- **The decoders agree** on all 62,626 instructions of Doppio's program.
- **102 of 171 forms are proved,** those without a memory operand: for every register value and flag, Kraken allows whatever Rattle allows. [Two kinds of state are left out](proofs/forms/README.md#what-is-assumed).
- **On real chips, no result fell outside both models:** the same 168,320 cases ran on an Intel Xeon Platinum 8488C and an AMD EPYC 9R14. 5,200 results on each fit Rattle only. All are writes to read-only memory, which [Doppio's README](https://github.com/leanprover/doppio#what-you-trust) leaves out of its description on purpose, because such a write ends the process.
- **69 of 340 form and vendor pairs are undecided.** Too many of their unaligned memory cases were too large to finish. In the release run their share fell below our 1% limit only because there were more easy cases, so [rule C7](notes/RULE-CHANGES.md) keeps them undecided.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/agreement-dark.svg">
  <img alt="Map of 340 form and vendor pairs: 203 proved and tested, 67 tested, 69 undecided, 1 possible hole" src="docs/img/agreement-light.svg">
</picture>

The one possible hole, in one command:

<img alt="Terminal: try.py shows that Rattle allows a cleared upper half after bsrl of zero on Intel, and Kraken does not" src="docs/img/terminal-bsrl-light.svg">

## The question

[Doppio](https://leanprover.github.io/doppio/), by three authors at AWS, is a proof checker written in x86-64 assembly and proved correct in Lean. The proof assumes that [Kraken](https://github.com/AeneasVerif/kraken), a formal model of the processor, describes each instruction correctly. If Kraken were wrong about an instruction, the proof would still pass and the program could still misbehave.

[Rattle](https://github.com/anthropics/rattle), from Anthropic, comes with a separately written Lean model of the same processors. So we ask, for each instruction form Doppio uses:

> From the same registers, flags and memory, do both models allow the same outcomes?

Doppio's authors [list this check as a next step](https://leanprover.github.io/doppio/): "do both models allow the same outcomes for each instruction Doppio uses?" They plan to run their own. This one is independent and not connected to theirs.

**Direction matters.** If Rattle allows an outcome that Kraken forbids, that is a possible hole in what Doppio's proof assumes. If Kraken allows more, the proof is only more cautious.

## Three kinds of evidence, kept apart

| | Evidence | What it can show | What it cannot |
|---|---|---|---|
| **Proof** | Lean theorems over both models | Kraken covers Rattle for every input to that form, apart from the listed exceptions | that either model matches a real chip |
| **Tests** | recorded, seeded cases run through both models | a difference, with an example | that there are no others |
| **Referee** | 168,320 of the seeded cases on one Intel and one AMD processor, without invalid addresses and without the `shape` cases that leave 69 pairs undecided | that a model forbids what a chip does | everything a chip might do |

## What would prove us wrong

Each hypothesis has a threshold and a way to refute it, fixed before the main comparison (by a commit in this repository, with no outside timestamp). Full text: [HYPOTHESES.md](HYPOTHESES.md).

| | Hypothesis | Refuted by | Status |
|---|---|---|---|
| **H1** | Kraken covers Rattle on every form | one outcome Rattle allows and Kraken forbids | **refuted** by `bsrl` of zero on Intel; 69 other pairs undecided |
| **H2** | Doppio's decoder and Rattle's agree on Doppio's real binary | one instruction read differently | supported |
| **H3** | The harness catches every planted error | one planted error missed | **refuted**: each of three case sets missed 1 or 2 of 77; together they caught all 77 |
| **H4** | Building Rattle on a newer Lean changed no result | one result that differs | pending |
| **H5** | The cases reach inputs that Doppio's own processor test leaves out | one listed input class not reached | supported |

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/img/detection-dark.svg">
  <img alt="Line chart: with 300 cases for each form, the tests catch 76 of 77 planted errors" src="docs/img/detection-light.svg">
</picture>

Two differences were placed outside H1 before any case ran, because they follow from how Doppio uses Kraken: writes to read-only memory, and accesses to invalid addresses. They are in every results table. [notes/HARNESS-BUGS.md](notes/HARNESS-BUGS.md) lists the known faults of our own harness.

## Check it yourself

You need Python 3, git, a C compiler and [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) on your `PATH`.

```sh
git clone https://github.com/Vivek0712/x86-crosscheck
cd x86-crosscheck
scripts/fetch-models.sh                               # both models and Doppio's program, pinned and hash-checked
scripts/build.sh                                      # builds both models and the harness, about 5 minutes
./try.py "0f bd c3" rax=0xffffffffffffffff rbx=0      # ask both models about one instruction
```

| To check | Run |
|---|---|
| the proofs | `proofs/check.sh` |
| the decoders on Doppio's program | `python3 compare/decode_all.py` |
| the comparison | `python3 compare/sweep.py --name release --read-all --main 10000`, then `python3 compare/sweep_table.py release` (22 minutes on 4 threads) |
| the planted errors | `planted/run_planted.sh` |
| your own processor | [cpu/README.md](cpu/README.md) |
| all of it on a new cloud machine | [cloud/](cloud) |

**Found a case where we are wrong?** That is the most useful thing you can send. Open a [counterexample](.github/ISSUE_TEMPLATE/counterexample.yml).

## Limits

- One instruction at a time, in 64-bit user code, on one processor core. No memory ordering between cores, paging, interrupts, timing or vector instructions.
- `syscall` is not compared: Kraken gives it no meaning, and Doppio describes it separately.
- The models are only partly independent. Both follow Intel's manual, so a shared misreading would look like agreement. An example of a shared choice: for `bsrq` of zero both keep the destination, as Intel's current manual says, while its older text left the result undefined. Our comparison cannot see that. Rattle's decoding tables also derive from Intel XED.
- Nothing here changes Doppio's theorem. It tests one of the theorem's assumptions.

## Where things are

| Path | What it is |
|---|---|
| [RULES.md](RULES.md) | How states, outcomes, faults and undefined flags are compared |
| [HYPOTHESES.md](HYPOTHESES.md) | Claims, thresholds and what refutes them |
| [notes/RULE-CHANGES.md](notes/RULE-CHANGES.md) | Every change to the rules, with its time and reason |
| [notes/PRIOR-ART.md](notes/PRIOR-ART.md) | Earlier work, usable test sets, and how independent the models are |
| [harness/Common.lean](harness/Common.lean) | The comparison itself, which imports neither model |
| [compare/](compare) | Case generators, the sweep and the decoder comparison |
| [planted/](planted) | The errors planted to test the tests |
| [cpu/](cpu) | Runs the same cases on a real processor |
| [proofs/](proofs) | Theorems over both models |
| [results/](results) | Tables. The raw records of the sweep are too large to ship; the seed and hashes to make them again are here |
| [notes/REVIEW.md](notes/REVIEW.md) | An adversarial review of every claim, by a separate AI agent that wrote none of this work |
| [cloud/](cloud) | The scripts that run a job on a fresh machine |
| [scripts/figures.py](scripts/figures.py) | Draws every figure from `results/` |

## Pinned versions

| Project | Commit | Licence |
|---|---|---|
| [Doppio](https://github.com/leanprover/doppio) | `83734e6` | Apache-2.0 |
| [Kraken](https://github.com/AeneasVerif/kraken), as bundled with Doppio | `f354d1e3` | MIT |
| [Rattle](https://github.com/anthropics/rattle) x86 model | `3237c14` | Apache-2.0 |

## Licence and citation

Built with Claude, an AI model from Anthropic, which also publishes Rattle. The proofs are checked by Lean and everything else can be rerun.

Apache-2.0. See [NOTICE](NOTICE) for the parts that come from other projects and [CITATION.cff](CITATION.cff) to cite this work. This project is not affiliated with the authors of Doppio, Kraken or Rattle, and neither AWS nor Anthropic has reviewed or endorsed it.
