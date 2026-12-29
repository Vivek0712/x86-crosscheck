# Kraken allows what Rattle allows: theorems for the forms without a memory operand

Lean 4.37.0. No `sorry`, no `native_decide`, no `bv_decide`. Every theorem rests on `propext`, `Classical.choice` and
`Quot.sound` at most. Both models are used as they are.

## The result

| Forms | Number | What is proved |
|---|---|---|
| Registers, immediates and jump labels | 102 | all states, all registers, all immediate bytes, from the bytes through both decoders |
| `leal`, `leaq`, `prefetcht0` | 3 | all states and any address, from the decoded instruction. From bytes: any distance, but only the 526 choices of registers and scale that occur in the binary (all its 807 encodings) |
| Memory operands, `push`, `pop`, `call`, `ret`, `syscall` | 66 | not attempted |
| All forms of `notes/FORMS.tsv` | 171 | |

One row for each form is in `STATUS.csv`. Two kinds of states are left out, because the models differ there. See below.

## The statement

`Covers p c d i len` (`Spec.lean`) is about an instruction of `len` bytes that Doppio's decoder reads as `d` and Rattle's
as `i`, a profile `p` and a processor `c`. For **every** Kraken state and **every** Rattle state that are related:

1. Rattle allows at least one end.
2. For every end that Rattle allows, Kraken allows an end that is the same.

- **Related:** the 16 registers, `rip`, CF, PF, AF, ZF, SF, OF and DF are equal.
- **The same end:** the two states after it are related again, nothing else in Rattle's registers changed (r16 to r31, system flags, segments, vector, mask, x87 and control registers, hidden state), and Kraken's memory and vector registers did not change. Or both are a divide error. An end where Rattle is stuck or faults in another way is never the same as anything.
- **Undefined flags are sets.** Rattle asks for an answer, and the theorem holds for every answer that the profile admits. If Kraken fixed a flag that Rattle leaves open, the theorem would be false. `sub_zero_is_not_and_self` shows this at work.

The main theorem (`Covered.lean`):

```lean
theorem kraken_covers_rattle (p : X86.Profile) (c : X86.CpuModel) (len : Nat) {d : Decoded} {i : X86.Instr}
    (h : conv d = some i) : Covers p c d i len
```

It holds for every profile and every processor of Rattle's model, so also for the manual profiles of Intel and AMD
(`kraken_covers_both_manuals`). `conv` translates an instruction from Kraken's syntax to Rattle's. It need not be trusted in the
theorems from bytes: there both decoders run, and `BytesCovered` does not mention `conv`.

```lean
def BytesCovered (bs : List Byte) : Prop :=
  ∀ (p : X86.Profile) (c : X86.CpuModel), c.has .cmov = true →
    ∃ d i, Doppio.Bytes.decode (bs.map BitVec.toNat) = some (d, bs.length) ∧
      X86.decodeBytes (dialect c) bs = some i ∧ Covers p c d i bs.length
```

Each form has one theorem of this kind, named after the form, for example `addq_imm_r64`. It speaks of each way of encoding the form
that occurs in the checker binary, with any registers and any immediate bytes. `form_encodings.py` checks that all 8,206
different encodings without a memory operand are among them.

## What is assumed

- **One direction.** Kraken allows all that Rattle allows. Kraken may allow more. No theorem here says that it does not.
- **`Mode`:** 64-bit code, and no indirect branch is waiting for ENDBR.
- **`Inside`:** the target of a jump is canonical, and a 32-bit `bsr` has a source that is not zero if the profile may clear the upper half (Intel's manual, not AMD's). `Differences.lean` proves for these states that the models differ: for `jmp`, and for `bsrl` if the upper half of the destination was not zero. See `notes/PROOF-FINDINGS.md`.
- **CMOV:** the processor has it. Rattle's decoder asks. Every 64-bit processor does.
- **One instruction.** Fetching the bytes from memory, page faults on code, interrupts and single step are not in the statement.

## Can the statement fail?

Two false statements of the same shape are refuted in `Differences.lean`:

- `inc_is_not_add_one`: Kraken's `inc` does not cover Rattle's `add` of 1. Only CF differs.
- `sub_zero_is_not_and_self`: Kraken's `sub` of 0 does not cover Rattle's `and` of a register with itself. Only AF differs, and only on one of Rattle's paths.

`States.lean` shows that the hypotheses can be met: every Rattle state has a related Kraken state, and `example64` is a 64-bit
user process.

## What a reader must trust

- Lean's kernel, and the compiled files of the two models being those of their sources.
- `Spec.lean`: 175 lines, the whole meaning of the claim.
- `kraken` in `Spec.lean`, which repeats what Doppio's `step` does with a decoded instruction (`Doppio/Headline/Process.lean`).
- `harness/DoppioDecode.lean`, a copy of Doppio's decoder.
- `kernel_rfl` (`Bytes.lean`) is a tactic of ours. It need not be trusted: it hands the kernel a proof by reflexivity, and the kernel checks it.

## Run it

```
proofs/check.sh
```

It compiles all from nothing, prints the axioms of each theorem to `build/forms/axioms.tsv`, fails on any other axiom, and
writes `STATUS.csv` again. `JOBS=1` needs less memory.

## Files

| File | Content |
|---|---|
| `Spec.lean` | the statement |
| `Wp.lean`, `Flags.lean`, `Regs.lean`, `Basic.lean` | rules to walk Rattle's requests, each flag, register writes |
| `Arith.lean`, `Moves.lean`, `Shifts.lean`, `MulDiv.lean` | one theorem for each family |
| `Covered.lean` | `conv` and the main theorem |
| `Bytes.lean`, `Forms*.lean` | from bytes, one theorem for each form |
| `States.lean`, `Differences.lean` | example states, the two differences, the two false statements |
| `Audit.lean` | pins the statements, prints the axioms |
| `form_encodings.py` | the check against the binary, `STATUS.csv` |
