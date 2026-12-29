# The processor as referee

Runs the project's cases on a real x86-64 processor, one instruction at a time, and asks whether what it did is allowed by Kraken's set and by Rattle's set (RULE-CHANGES.md, C4).

**Status:** run on 29 December 2026 on an Intel Xeon Platinum 8488C and an AMD EPYC 9R14, with 133 hand-written cases. On both, 111 of 111 controls passed and 132 results were allowed by both models. The other case, a write to a read-only page, is allowed by Rattle only. A larger run is in progress.

## Run it

On any x86-64 Linux machine with gcc and Python 3.8 or later (Ubuntu 24.04 is the reference):

```
../run.sh --full --out records.jsonl cases.jsonl          # both models' sets, with --full
gcc -O2 -Wall -o runner runner.c
python3 controls.py ./runner --forms ../notes/FORMS.tsv --work out/controls     # must end with "failed": 0
python3 cases.py cases.jsonl cases.bin
./runner --cpu > cpu.json
./runner --forms ../notes/FORMS.tsv --repeat 2 cases.bin > obs.jsonl
python3 judge.py --cpu cpu.json --obs obs.jsonl --records records.jsonl --forms ../notes/FORMS.tsv --out out/judged
```

On a fresh machine: `make-bundle.sh bundle.tar.gz cases.jsonl records.jsonl`, then `BUNDLE=bundle.tar.gz job-cpu.sh` as root. It runs the controls first and stops if one fails.

| File | What it does |
|---|---|
| `runner.c` | runs cases, prints the end states. C and libc only |
| `cases.py` | JSONL to the binary form the runner reads. A case's id is a hash of its bytes and state |
| `judge.py` | verdicts, tables, findings, planted errors on real data |
| `controls.py` | self-tests worked out by hand, refusals, planted errors |
| `job-cpu.sh`, `make-bundle.sh` | the cloud job and its input |
| `smoke/engine_signal.h` | a second, weaker way to run a case, without ptrace. For tests only |

## How a case runs, and why this way

The runner uses `ptrace`: a parent process controls a child from outside.

1. The parent forks a child, which maps a stub page holding `syscall; int3`.
2. Through the stub, the parent makes the child unmap everything else and map exactly the pages of the case.
3. The parent writes the page contents, then makes the child unmap the stub itself.
4. The parent reads `/proc/PID/maps`. If the map is not exactly the case's pages, the case is "not run".
5. The parent sets all registers and flags, reads them back, and asks for one single step.
6. The parent reads the registers, the signal and every mapped byte, then kills the child.

The reason for the effort: an address that the case calls unmapped must really be unmapped. With a signal handler or a code template inside the tested process, a stray access could land in the tester's own memory and look fine. Here no register, no byte and no page of the tester is in reach of the instruction. The kernel is the only other party.

- **Exactly one instruction.** Only the trap that the processor raises after one step (`TRAP_TRACE`) counts as a normal end.
- **Faults.** SIGFPE with code "integer divide" is `divide`. SIGSEGV and SIGBUS (stack fault) are `memory`. Anything else is `other:` and a name. Signal, code, address and the state at the fault are recorded.
- **Frame.** x87 state, MXCSR, xmm registers, segment registers and the system flags are compared before and after. The upper parts of ymm and zmm, mask registers and protection keys are not.
- **Two runs.** Each case runs twice in the job. A second, different outcome is written on its own line and judged too.
- **Decoder.** The runner decodes the bytes itself, only to name the form, check the length and find the memory operand. `syscall` and every form outside `notes/FORMS.tsv` are refused.

## Not run

These get a reason and never count as agreement:

- a page the kernel refuses, or outside user space; an operand in the vsyscall page
- rights that the processor lacks (w or x without r)
- bytes outside the decoder's table, a form outside the list, a length that does not fit
- a malformed case (the same page twice). The trap flag cannot be asked for, as the case format has no field for it
- **the code page:** the models take the instruction from outside memory, a processor needs it in memory. The runner lays the bytes at `rip` and adds the rights r and x to that page. If the instruction's own operand could notice this, the case is refused

## Verdicts

| Verdict | Meaning |
|---|---|
| `both` | the outcome is in Kraken's set and in Rattle's set |
| `only-kraken`, `only-rattle` | it is in one set only |
| `neither` | it is in no set |
| `not-run` | see above |
| `not-judged` | a model gave no set, the set is incomplete and lacks the outcome, or a side is missing |

Flags that a model leaves undefined may have any value, because membership is tested on its mask of allowed flag values. Rattle's set is the one for the vendor of the processor. `outside-kraken` in the tables is the column that matters for Doppio. Outcomes where Kraken refuses the state are counted apart, because a refusal claims nothing about the processor.

## What this shows

- An outcome outside a set refutes that model for that state, unless the harness, the kernel or the hypervisor is at fault. The full record is in `findings.jsonl`, so it can be run again.
- It can expose a mistake that both models share. Comparing the models cannot.

## What it cannot show

- **One allowed behaviour of one chip.** An outcome inside a set does not show that the set is right. The set may allow too much, and another chip may do something else.
- **No proof.** It covers the cases that ran, nothing more.
- **A virtual machine.** The job runs under a cloud hypervisor and a Linux kernel. Both are trusted. The hypervisor could in principle emulate an instruction or hide a feature. `cpu.json` and `machine.txt` record what is visible.
- **Undefined flags** are seen as this chip sets them. That says nothing about what the manual promises.
- **Only from a single step.** Behaviour that depends on neighbouring instructions, interrupts, other threads or memory ordering is not seen. Tearing and repeated accesses are not seen either.
- **Memory effects are read afterwards.** A write of the value that was already there, and a read that changes nothing, are invisible.
- **Page rights** are those Linux sets up. The case's code page has more rights than the case says.

## Controls

`controls.py`: 43 self-tests, 12 refusals, 13 errors planted in cases that then run on the processor, 18 changes to observations (16 must become `neither`, one must become `not-run`, and one is an allowed change of an undefined flag), and 12 checks of the judge alone. After the run, `judge.py` plants up to 8 errors in up to 3 real observations of each form and fails if one is missed (`planted.csv`).

## Tested so far

There was no x86-64 processor where this was written. Everything below is OBSERVED on an ARM Mac, in emulators.

- `runner.c` compiles without warnings with clang for x86-64 Linux. **Not tried: gcc on Ubuntu.**
- The ptrace part (setting up the child, stepping, reading back) **has never run on x86-64**. The emulators at hand do not support it. Its sequence of steps ran as an ARM copy, `smoke/proto_arm64.c`, on a real Linux 6.10 kernel: the child ends up with exactly the wanted pages, a page without rights can be written and read back by the parent, and a normal step and a fault are told apart.
- The rest of the runner ran with the engine in `smoke/` under QEMU's user mode: all 111 checks pass (`smoke/results/`). `job-cpu.sh` ran that way with stand-ins for gcc and apt, up to the judge, which refused the emulator as it should; it also stopped when a control was made to fail.
- Under Rosetta the same controls report failures, all of them wrong AF or PF flags or a missing fault for a non-canonical address. That is a fault of the emulator that the controls caught, and the reason why no emulator can be the referee. `judge.py` refuses emulators unless `--smoke` is given.
- The runner's decoder walked the whole Doppio binary: 62,626 instructions, and the count of each of the 171 forms equals `notes/FORMS.tsv` (`smoke/walk_binary.py`).
- Speed on a real processor is unknown. The ARM copy did about 400 cases a second on one core of a busy machine; at that rate 100,000 cases, twice each, take about two minutes on four cores. The job measures its own speed first.
