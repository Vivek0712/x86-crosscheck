#!/usr/bin/env python3
"""Checks that the byte theorems leave out no encoding of the checker binary, and writes STATUS.csv.

  form_encodings.py                 check, and write STATUS.csv
  form_encodings.py --write-address also write FormsAddress.lean, the list of lea and prefetch encodings

Input: results/decode_all.jsonl.gz (every instruction of the binary) and notes/FORMS.tsv (the 171 forms). It reads the
statements of the theorems in Forms*.lean, computes for each the byte strings that it speaks of, and looks up every
encoding of the binary that has no memory operand.
"""
import collections, csv, gzip, itertools, json, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
W = HERE.parent.parent
ANY = None  # an immediate byte: any value

# The encoders of Bytes.lean.
WIDTH = {".W8": 8, ".W16": 16, ".W32": 32, ".W64": 64}
def rex(w, r, b):
    return [0x40 + (8 if w == 64 else 0) + r // 8 * 4 + b // 8] if w == 64 or r >= 8 or b >= 8 else []
def pre(w): return [0x66] if w == 16 else []
def modrm(r, b): return 0xC0 + r % 8 * 8 + b % 8
def rr(w, op, r, b): return pre(w) + rex(w, r, b) + op + [modrm(r, b)]
def ext(w, op, k, b, rest): return pre(w) + rex(w, 0, b) + op + [modrm(k, b)] + rest
def rex8(r, b): return 0x40 + r // 8 * 4 + b // 8
SCOPE = dict(rex=rex, pre=pre, modrm=modrm, rr=rr, ext=ext, rex8=rex8)


def to_python(expr):
    """`rr .W32 [0x39] (num a) (num b)` as Python. Only the shapes used in Forms*.lean are known."""
    e = re.sub(r"BitVec\.ofNat 8 ", "", expr)
    e = re.sub(r"\(num (\w+)\)", r"\1", e)
    e = re.sub(r"(?<!\.)\bnum (\w+)", r"\1", e)
    e = re.sub(r"(\w+)\.num\b", r"\1", e)
    e = re.sub(r"\.W\d+", lambda m: str(WIDTH[m[0]]), e).replace(" / ", " // ").replace("++", "+")
    arg = r"(\w+|\[[^\]]*\])"
    for name, n in (("rr", 4), ("ext", 5), ("modrm", 2), ("rex8", 2), ("rex", 3), ("pre", 1)):
        e = re.sub(r"\b%s %s" % (name, " ".join([arg] * n)), lambda m: "%s(%s)" % (name, ", ".join(m.groups())), e)
    return e


def statements():
    """(theorem, [(binders, expression)]) for each theorem of the generated files."""
    for f in [HERE / "FormsImm.lean", HERE / "FormsOne.lean"] + sorted(HERE.glob("FormsTwo*.lean")):
        for name, body in re.findall(r"^theorem (\w+)(.*?) := by$", f.read_text(), re.S | re.M):
            head, _, _ = body.partition(" :\n")
            rows = re.findall(r"(?:∀ (.*?), )?BytesCovered \((.*?)\)+(?: ∧)?$", body, re.M)
            out = []
            for binders, expr in rows:
                expr += ")" * (expr.count("(") - expr.count(")"))
                out.append((re.findall(r"\(([\w ]+) : (\w+)\)", head + " " + binders), expr))
            if not out:
                sys.exit("no statement read from " + name)
            yield name, out


def instances(binders, expr):
    names, ranges = [], []
    for vs, ty in binders:
        for v in vs.split():
            names.append(v)
            ranges.append({"Reg64": range(16), "Legacy8": range(8), "Byte": [ANY]}[ty])
    code = compile(to_python(expr), expr, "eval")
    for vals in itertools.product(*ranges):
        yield tuple(eval(code, dict(SCOPE), dict(zip(names, vals))))


GPR = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()


def split_address(b):
    """An encoding of lea or prefetch as (bytes before the distance, distance, Rattle's instruction with distance `v`)."""
    i = 0
    rex_ = b[0] if b[0] & 0xF0 == 0x40 else 0
    i += 1 if rex_ else 0
    lea = b[i] == 0x8D
    i += 1 if lea else 2
    mod, reg, rm = b[i] >> 6, b[i] >> 3 & 7, b[i] & 7
    i += 1
    index, base = "none", None
    if rm == 4:
        sib = b[i]
        i += 1
        k = (sib >> 3 & 7) + (8 if rex_ & 2 else 0)
        if k != 4:
            index = f"(some ⟨.{GPR[k]}, .x{1 << (sib >> 6)}⟩)"
        if not (sib & 7 == 5 and mod == 0):
            base = (sib & 7) + (8 if rex_ & 1 else 0)
        wide = mod == 0 and base is None
    else:
        wide = mod == 0 and rm == 5
        if not wide:
            base = rm + (8 if rex_ & 1 else 0)
    size = 4 if wide or mod == 2 else 1 if mod == 1 else 0
    if len(b) - i != size:
        sys.exit("cannot read " + b.hex())
    if wide and rm == 5:
        origin = ".rip"
    else:
        origin = f"(.regs {'none' if base is None else f'(some .{GPR[base]})'} {index})"
    seg = ".ss" if base in (4, 5) else ".ds"
    a = f"⟨{seg}, {origin}, v, .b64⟩"
    instr = f".move (.lea .{'b64' if rex_ & 8 else 'b32'} .{GPR[reg + (8 if rex_ & 4 else 0)]} {a})" if lea else f".cache (.prefetch .t0 {a})"
    return b[:i], b[i:], instr


def write_address(address):
    out = ["import Bytes", "", "/-!", "# lea and prefetch: every encoding of the binary", "",
           "Written by `form_encodings.py --write-address`. These forms have an address, but no access to memory. The theorems",
           "`cover_lea` and `cover_prefetch` hold for any registers, scale and distance, from the decoded instruction. Here both",
           "decoders are run on each choice of registers and scale that occurs in the checker binary, for ANY distance. Choices",
           "that do not occur are not here.", "-/", "", "namespace XForms", "open X86 (Byte)", ""]
    hexes = lambda b: ["0x%02x" % x for x in b]
    for form, encs in sorted(address.items()):
        encs = [split_address(bytes.fromhex(e)) for e in sorted(encs)]
        shapes = {}
        for head, dist, instr in encs:
            if (head, len(dist)) in shapes:
                continue
            k = shapes[(head, len(dist))] = len(shapes)
            vs = [f"b{n}" for n in range(len(dist))]
            binder = f" ({' '.join(vs)} : Byte)" if vs else ""
            out.append(f"theorem {form}_shape{k}{binder} : BytesCovered [{', '.join(hexes(head) + vs)}] := by")
            out.append(f"  decode_imm (fun v => {instr}) by relD_dispS {len(vs)} [{', '.join(vs)}] rfl (by decide) over"
                       if vs else "  decode_all")
        parts = [encs[i:i + 100] for i in range(0, len(encs), 100)]
        for n, part in enumerate(parts):
            out += ["", f"def {form}_{n} : List (List Byte) := ["]
            out.append(",\n".join("  [" + ", ".join(hexes(h + d)) + "]" for h, d, _ in part) + "]")
            out += ["", f"theorem {form}_{n}_covered : ∀ bs ∈ {form}_{n}, BytesCovered bs := by"]
            for h, d, _ in part:
                out.append(f"  refine List.forall_mem_cons.2 ⟨{' '.join([f'{form}_shape{shapes[(h, len(d))]}'] + hexes(d))}, ?_⟩")
            out.append("  exact fun _ h => nomatch h")
        out += ["", f"/-- The {len(encs)} encodings of the binary, in {len(shapes)} choices of registers and scale. -/",
                f"def {form}_encodings : List (List Byte) := " + " ++ ".join(f"{form}_{n}" for n in range(len(parts))), "",
                f"theorem {form} : ∀ bs ∈ {form}_encodings, BytesCovered bs := by", "  intro bs h"]
        if len(parts) == 1:
            out.append(f"  exact {form}_0_covered bs h")
        else:
            out.append(f"  simp only [{form}_encodings, List.mem_append] at h")
            pat = "h"
            for _ in range(len(parts) - 1):
                pat = f"({pat}) | h"
            out.append(f"  rcases h with {pat}")
            out += [f"  · exact {form}_{n}_covered bs h" for n in range(len(parts))]
        out.append("")
        print(f"{form}: {len(encs)} encodings, {len(shapes)} choices of registers and scale")
    out.append("end XForms")
    (HERE / "FormsAddress.lean").write_text("\n".join(out) + "\n")


def main():
    binary, address = {}, collections.defaultdict(set)
    total = 0
    with gzip.open(W / "results/decode_all.jsonl.gz", "rt") as f:
        for line in f:
            r = json.loads(line)
            if r["dialect"] != "intel":
                continue
            total += 1
            op = r["doppio"].split()[0]
            if op.startswith(("lea", "prefetch")):
                address[{"lea.32": "leal_m32_r32", "lea.64": "leaq_m64_r64", "prefetcht0": "prefetcht0_m8"}[op]].add(r["bytes"])
            elif "[" not in r["doppio"] and op.split(".")[0] not in ("push", "pop", "call", "ret", "syscall"):
                binary.setdefault(r["bytes"], [r["doppio"], 0])[1] += 1
    if "--write-address" in sys.argv:
        write_address(address)

    by_shape, count = collections.defaultdict(dict), {}
    for name, rows in statements():
        count[name] = 0
        for binders, expr in rows:
            for inst in instances(binders, expr):
                mask = tuple(i for i, x in enumerate(inst) if x is ANY)
                by_shape[(len(inst), mask)][tuple(x for x in inst if x is not ANY)] = name
    missing, seen = [], collections.Counter()
    for enc, (text, n) in binary.items():
        b = bytes.fromhex(enc)
        hits = {d[key] for (length, mask), d in by_shape.items() if length == len(b)
                for key in [tuple(x for i, x in enumerate(b) if i not in mask)] if key in d}
        if len(hits) != 1:
            missing.append((enc, text, sorted(hits)))
        for h in hits:
            count[h] += 1
            seen[h] += n

    listed = re.findall(r"^  \[(0x[^\]]*)\]", (HERE / "FormsAddress.lean").read_text(), re.M)
    listed = {"".join(x[2:] for x in l.split(", ")) for l in listed}
    wanted = set().union(*address.values())

    # STATUS.csv
    forms = list(csv.DictReader(open(W / "notes/FORMS.tsv"), delimiter="\t"))
    names, tally = set(), collections.Counter()
    with open(HERE / "STATUS.csv", "w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["mnemonic", "operands", "status", "theorem", "uses", "encodings_in_binary", "note"])
        for r in forms:
            ops = [] if r["operands"] in ("-", "") else r["operands"].split(",")
            name = "_".join([r["mnemonic"]] + ops)
            if name in count:
                note = "all states, registers and immediates, from bytes"
                if name == "bsrl_r32_r32":
                    note += "; except a zero source under a profile that may clear the upper half (difference 1)"
                if "label" in ops:
                    note += "; except a target that is not canonical (difference 2)"
                row = ["proved for all states", name, r["uses"], count[name], note]
                names.add(name)
                if seen[name] != int(r["uses"]):
                    print(f"  {name}: {seen[name]} instructions here, {r['uses']} in FORMS.tsv")
            elif name in address:
                row = ["partly", name, r["uses"], len(address[name]),
                       "all states, any address from the decoded instruction; from bytes any distance, but only the choices of registers in the binary"]
            else:
                why = ("system call: Kraken gives it no meaning" if r["mnemonic"] == "syscall" else
                       "uses the stack in memory" if r["mnemonic"][:4] in ("push", "popq", "call", "retq") else "memory operand")
                row = ["not attempted", "", r["uses"], "", why]
            tally[row[0]] += 1
            out.writerow([r["mnemonic"], r["operands"]] + row)

    unnamed = sorted(set(count) - names)
    print(f"instructions in the binary: {total}")
    print(f"different encodings without a memory operand: {len(binary)}, not in a theorem: {len(missing)}")
    print(f"different lea and prefetch encodings: {len(wanted)}, not in FormsAddress.lean: {len(wanted - listed)}")
    print("forms: " + ", ".join(f"{v} {k}" for k, v in tally.items()) + f", {len(forms)} in all")
    for m in missing[:20]:
        print("  MISSING", *m)
    if unnamed:
        print("  theorems without a form:", *unnamed)
    sys.exit(1 if missing or wanted != listed or unnamed else 0)


main()
