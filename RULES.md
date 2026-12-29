# Rules of the comparison

Locked before any comparison ran. Later changes go in `notes/RULE-CHANGES.md` with the reason. The Lean form of these rules is `harness/Common.lean` (built by `harness/build_common.sh`). Where the two differ, that is a bug to report.

Statements about the models below come from reading their sources. They are INFERRED unless marked VERIFIED.

## 1. What is compared

One instruction, run once, from one state, in both models. Input: the instruction's bytes and a state. Output: the set of outcomes that each model allows. Bytes, state and seed are the same for both.

- **Kraken side:** Doppio's decoder (`Doppio.Bytes.decode`), then the meaning Doppio gives the result in `Doppio/Headline/Process.lean`, `step`.
- **Rattle side:** Rattle's decoder (`decode`), then `Instr.run`.

Nothing here runs on a processor. A result says that two models agree or differ, not which one is right.

## 2. Shared state

| Part | Content |
|---|---|
| Registers | the 16 general registers, 64 bits, by hardware number (rax rcx rdx rbx rsp rbp rsi rdi r8 to r15) |
| `rip` | address of the instruction at the start, address of the next one at the end |
| Status flags | CF PF AF ZF SF OF, numbered 0 to 5 |
| Direction flag | DF, clear at the start (Doppio's `Entry` and the Linux convention) |
| Memory | a finite list of whole 4096-byte pages, each with rights r, w, x and all 4096 bytes defined. Everything else is unmapped |

**Whole pages only.** Rattle translates one address per page. A half-mapped page cannot exist for it, though Kraken could express one.

**The frame.** Each adapter also checks that nothing else changed: in Kraken the vector registers and which addresses are mapped; in Rattle the other fields of `Regs` that can be compared (r16 to r31, segments, system flags, vector, mask and x87 state, `ssp`). The result is `Core.frameKept`. The adapter lists any field it cannot check.

**Memory writes.** The end state holds every byte that differs from the start. The Kraken adapter reads back every mapped byte, so a write to a wrong place is seen. A shortcut is allowed if it gives the same answer as the full read-back on a sample of at least 100 cases.

## 3. Outcomes

| Outcome | Kraken | Rattle |
|---|---|---|
| Next state | `.done` | `.ret` |
| Divide fault | `.divide_error` | `.divideError` |
| Memory fault | `nonmem_load`, `nonmem_store`, `nonmem_rmw` | `.pageFault`, `.stackFault`, and `.generalProtection` with code zero |
| Other fault, by name | `gp_unaligned`, `unaligned_sp` | every other exception |
| Not compared | `.unimplemented`, `Decoded.syscall`, bytes that do not decode | `.exit (.stuck _)`, `.stop`, `.resume`, bytes that do not decode, a request that section 5 does not answer |

For Doppio's forms in 64-bit user code, `.generalProtection` comes only from an address that is not canonical, in a data access or a jump target. That is why it counts as a memory fault. The adapter records which.

Only the kind of a fault is compared. Rattle also describes the registers and memory left behind by a fault (on Intel, for example, flags may already be written, choice `flagsBeforeStore`). Kraken describes nothing, so there is nothing to compare.

## 4. Kraken's set

Labels are `noLabels`, as in Doppio. The set holds every leaf of the `Effects` tree:

- **`undefined`**: every value of its type is allowed (`Effects.All` says "for all v"). The type is hidden when the program runs, so values are made with `from_hash h`.
  - For `StatusFlags`, `h` from 0 to 63 gives all 64 values.
  - For `Bool`, `h` in {0, 1} gives both.
  - In Doppio's forms a path with one `undefined` node may be of either type, so all 64 are used. A path with two or more holds only `Bool` nodes (`mul`, `imul`, shifts), so {0, 1} is used at each.
  - `undefined` over a whole register occurs only for 16-bit `bswap`, `shld` and `shrd`. None is one of the 171 forms. The adapter must refuse them as `tooWide`.
- **`nonmem_*`**: a memory fault. The continuation (device memory) is not followed, because `Effects.All` is `False` there.
- **`require_read_access`, `require_write_access`, `require_exec_access`**: followed as if granted, because `Effects.All` drops them. So Kraken, as Doppio's main theorem uses it, has no page rights.

**Refusal.** `Effects.All post` is `False` for every `post` if any branch ends in something other than `.done`. A set with a fault in it is therefore a refusal of the state: Doppio's `step` has no step there, so Doppio's theorem cannot hold of a run that gets there. A refusal claims nothing about what the processor does.

## 5. Rattle's set

### Configuration

Each case runs twice, with the profiles `Vendor.intel.profile` and `Vendor.amd.profile`. These are the profiles of evidence level `manual` (`CpuModel.profile .manual`). Results are kept apart and never merged.

- Mode: 64-bit user code, `cpl = 3`, `cs = flatCode64`, `ss = flatData`, data segments null with base 0.
- System registers as in `x86-user/lean/X86User/Exec/SystemRegs.lean`: 4-level paging, no shadow stack or branch tracking, no breakpoints, no single step, no LASS, no address tags, no APX. AC is clear, so no alignment checks.
- Processor: the features of x86-64-v3 as in `X86User/Exec/PlainHost.lean`, `features := reports`, and no hypervisor. That file's `manual` case is Intel only. The AMD case uses the same tables with vendor AMD.
- One processor, no devices, no interrupts.

**Why this is a fair reading**

- `manual` is the widest valid level. A named chip family (`measured`) only removes behaviours, so "no hole" under `manual` also covers every measured family of that vendor. A hole under `manual` may be absent on every measured chip, and the report must then say so by looking up `neverOn` in `Chip/Standing.lean`.
- Doppio is one user process with one thread, and nobody else writes its memory (`Doppio/Start/Os.lean` states this as a premise). So there is one processor and flat memory.
- The settings are those Rattle's own user-process model uses. `Instr.run` is the function that model's instruction cycle calls after fetch and decode. Breakpoints and single step, which the cycle adds, are off.
- `x86-user` itself is not built here. It adds the kernel, signals and threads, which Kraken does not have.

**What it leaves out:** interrupts and signals between instructions, a page fault that Linux repairs before restarting the instruction, code that changes while it runs, and Rattle's fetch. Doppio leaves these out too.

### How requests are answered

An instruction is a tree of requests (`Prog`). The adapter walks every branch:

| Request | Answer |
|---|---|
| `choice d` | every answer the profile admits |
| `any b` | every number from 0 to `b`, if `b` is at most 64. Otherwise `tooWide` |
| `translate la acc` | the address itself if its page is mapped with the right for `acc`, else a page fault: `notPresent` if unmapped, `permissions` if not. One answer, as the shared memory decides it |
| `load` | the bytes there now, own earlier stores included |
| `store`, `rmw` | done at once |
| `fence`, `changeTlb` | nothing |
| `persist f` | changes only what a fault restores, so nothing that is compared |
| all others | `notCompared` |

Stores may land at once because a lone processor always sees its own stores, and no other agent looks.

**`ChipResult`.** A flag that a manual leaves undefined is asked for as `choice (.free u)`. If the answer is yes, each such flag is any bit. If no, it is `CpuModel.result`, an unknown function of this processor. A claim about Rattle covers every such function, so the set is the union over all of them. For the integer results of Doppio's forms both vendors' `manual` profiles admit "yes", and the free answer already contains every value of the function. The adapter follows both answers, with `result` constantly zero in the second. If a profile does not admit "yes", the adapter must still put in every value.

**How an access is cut up.** Some choices only decide in which pieces, in which order or how often one access is made: `tearInLine`, `tearUnpromised`, `tearInsideLine`, `storeTearsMidLine`, `tearInsideWord`, `tearIntoBytes`, `loadsReorder`, `storesReorder`, `accessesReorder`, `linesTranslatedApart`, `pagesTranslatedTwice`, `laterFaultFirst`, `rmwTranslatesTwice`, `partialStoreOnFault`. With one processor and fixed translations they cannot change a normal outcome (HYPOTHESIS, tested by the stratum `shape`). To avoid up to 8! orders per access they may be answered "no" where the profile admits it. Such cases carry the tag `shape-fixed`. No other choice may be fixed.

**Budget.** At most 20,000 leaves per case. Beyond that, or if any branch is stuck, the set is marked `complete := false`.

## 6. States that are used

Stratum names are fixed. Every record names one.

| Stratum | States | Counts for H1 |
|---|---|---|
| `main` | registers and flags from edge values and random values; memory operands on mapped pages with the needed rights; jump targets canonical | yes |
| `divide` | `divl`, `divq` with divisor zero or a quotient that does not fit | yes |
| `unmapped` | an operand on a page that is not mapped, or that runs into one | yes |
| `bsr-zero` | `bsrl`, `bsrq` with source zero | yes |
| `rip` | operands counted from `rip` | yes |
| `shape` | memory forms, aligned and across lines and pages, with no shape choice fixed. Full search up to the budget, else at least 200 random paths | yes |
| `rights` | a write to a mapped page without w | no, reported beside H1 |
| `noncanonical` | a data address or jump target that is not canonical, or that wraps past 2^64 | no, reported beside H1 |

- Addresses outside the last stratum lie from `0x10000` to `2^47 - 4096`.
- Edge values are those of Doppio's own test (`EDGES` in `checker/forms/processor_test.py`), plus each value one above and below. Shift counts in `cl` cover 0 to 255.
- The same register may be used twice. `rsp` is used as operand and as address. ah, ch, dh and bh are used where the bytes allow it.
- `rights` is outside H1 because Kraken, as Doppio's main theorem uses it, does not claim to model rights. Doppio's second theorem (`Doppio.safe`, `Doppio/Headline/Safety.lean`) says that the program writes only bytes that it mapped itself and one stack slot.
- `noncanonical` is outside H1 because Kraken has no such notion. After a jump to such an address Doppio's `step` finds no code and stops. A data access there needs a mapped page that no operating system grants.
- Neither may be left out of a report. They are real differences between the models.

## 7. The groups

Write K for Kraken's set and R for Rattle's under one profile. Two outcomes are equal if the registers, `rip`, DF, changed bytes, frame bit and all six flags are equal, or if they are faults of the same kind.

| Group | Definition |
|---|---|
| **same** | K = R. Both complete, neither empty |
| **kraken-allows-more** | K does not refuse and R is a proper subset of K; or K refuses and R differs from K (tag `kraken-refuses`) |
| **rattle-allows-more** | K does not refuse and is a proper subset of R |
| **conflict** | K does not refuse, and neither set contains the other |
| **not-compared** | an adapter gave a reason, K is incomplete, a set is empty, or R is incomplete with nothing outside K |

- A refusal counts as allowing more because Doppio's proof gets no step from it, whatever the processor does. The raw difference is still listed under the tag.
- `same` where both sides fault has the tag `both-fault` and is counted on its own line.
- If R is incomplete but already holds an outcome outside K, the hole is certain and is reported, tagged `rattle-incomplete`.
- **rattle-allows-more** and **conflict** are the possible holes. Both contain an outcome that Rattle allows and Kraken forbids.
- A form's group is the worst over its cases: conflict, rattle-allows-more, kraken-allows-more, same. `not-compared` is counted separately and never hidden by another group.

**Flags are sets.** End states that differ only in flags share one entry with a 64-bit mask, one bit per combination of the six flags. This is exact, assumes nothing about flags being independent, and makes inclusion one bit operation.

VERIFIED in `Common.lean`: the mask test is exactly set inclusion (`nextsWithin_iff`); `same` means equal sets, both complete and nonempty (`same_sets`); in the groups `same` and `kraken-allows-more`, Kraken refuses or allows every outcome of Rattle's complete set (`no_hole`). These theorems are about the comparison, not about the adapters.

## 8. Decoded text

Both decoders are printed in one form, so that text equality means the same instruction:

- `mnemonic.width dst, src`, lower case, destination first. `movzx` and `movsx` name both widths, as in `movzx.32.8`.
- Conditions by Kraken's names: o no c nc z nz be a s ns p np l ge le g.
- Immediates as unsigned hex at the operand width. Memory as `[base+index*scale+disp]` with a signed decimal displacement, absent parts left out, and `rip` as a base. Relative targets as `rel=` and a signed decimal, from the end of the instruction.
- Shift by one is `imm 1`. `prefetcht0` has no width. The two registers of `xchg` between registers are sorted by number.

These are all the allowed adjustments. The length in bytes must be equal too. If Rattle's decoder meets a choice (`mayReject`, `reserved`), the answer is "decodes only on some processors", which is not agreement.

## 9. What a result means for Doppio

How Doppio uses Kraken, read in `Doppio/Headline/Process.lean`:

- **`syscall`** never reaches Kraken. `step` uses Doppio's own contract for Linux. Here it is always `not-compared`.
- **Conditional jumps** do not use Kraken's `jcc`. `step` computes the target itself and uses only Kraken's `CondCode.interp`. The adapter must copy that rule, so a result about a jump is about Doppio's rule and Kraken's conditions.
- **`prefetcht0`** has no special case in `Process.lean`. It is an ordinary decoded instruction, special only in the decoder, and Kraken's meaning is "go on to the next instruction".
- **Everything else** is `Instr.interp` under `Effects.All`.
- Code is read from the file, not from memory.

| Result | It means | It does not mean |
|---|---|---|
| same | in the tried states the two models allow the same | that a processor does this, or that untried states agree. Only a theorem over all states says that |
| kraken-allows-more | Doppio's theorem covers more than Rattle allows. Harmless for soundness | that Kraken is wrong |
| tag `kraken-refuses` | Doppio's proof would have failed if a run could get there | that the processor faults |
| rattle-allows-more, conflict | if Rattle is right and Doppio's program reaches such a state, the theorem may not hold on such a processor | that Doppio is wrong. The state may be out of reach, Rattle may be loose on purpose, or an adapter may be wrong |
| not-compared | nothing | agreement |

**Before a hole is reported as one:** reproduce it from its record alone, check it against both sources by hand, name the Rattle choice or rule behind it, say whether `Chip/Standing.lean` ever saw it on a chip, and say whether Doppio's program can reach the state. Mark the suspected cause as model, harness, by design or unknown.

No result here changes Doppio's theorem. It bears on one of the theorem's assumptions.

## 10. Records and labels

- One JSON object per line, as `XCheck.line` writes it. Every case that is not `same` holds the full state and both sets.
- Seeds are fixed in the scripts. Tables are made from the JSONL by script.
- VERIFIED is for theorems and for exhaustive runs over a stated finite space. A random search is OBSERVED, however large.
- With no hole in n random cases, the 95% upper bound on the share of such cases, under that generator only, is about 3/n. Quote n.
