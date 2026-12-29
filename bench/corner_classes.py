#!/usr/bin/env python3
"""corner_classes.py NAME CASES.jsonl RECORDS.jsonl [CASES RECORDS ...]

Counts compared cases in the classes that the docstring of Doppio's checker/forms/processor_test.py says it does not test,
and its README under "Limits". Whether a case is in a class is worked out here from its bytes and state, not from its labels.
Writes results/bench/corner-classes-NAME.csv: class, form, profile, compared cases, the same without cases already counted under
the same bytes and state, minimum of hypothesis H5.
Doppio's own figure for every class is none by its docstring; its test was not run here.
"""
import collections, csv, json, pathlib, sys

W = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(W / "planted"))
from coverage import form

REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
NEED = {"operand counted from rip": 1000, "division by zero": 1000, "division whose quotient does not fit": 1000, "bsr of zero": 1000}


def register(code):
    """The r/m register number of an instruction with ModRM mod 3."""
    i, rex = 0, 0
    if code[i] == 0x66: i += 1
    if code[i] >> 4 == 4: rex = code[i]; i += 1
    i += 2 if code[i] == 0x0F else 1
    return (code[i] & 7) + 8 * (rex & 1)


def is_rip(code):
    i = 0
    if code[i] == 0x66: i += 1
    if code[i] >> 4 == 4: i += 1
    i += 2 if code[i] == 0x0F else 1
    return i < len(code) and code[i] & 0xC7 == 5


def classes(c):
    code = bytes.fromhex(c["bytes"].replace(" ", ""))
    f = form(code)
    if not f:
        return f, []
    regs = [int(str((c["state"].get("regs") or {}).get(r, 0)), 0) for r in REGS]
    m = f.split()[0]
    out = []
    if any(k[0] == "m" for k in f.split()[1].split(",")) and is_rip(code):
        out.append("operand counted from rip")
    if m.startswith("div") and f.split()[1][0] == "r":
        w = 32 if m[-1] == "l" else 64
        b, hi = regs[register(code)] % 2**w, regs[2] % 2**w
        if b == 0: out.append("division by zero")
        elif hi >= b: out.append("division whose quotient does not fit")
    if m.startswith("bsr") and f.split()[1][0] == "r" and regs[register(code)] % 2 ** (32 if m[-1] == "l" else 64) == 0:
        out.append("bsr of zero")
    if m == "syscall": out.append("syscall")
    return f, out


def main():
    known = {"{} {}".format(*l.split("\t")[:2]) for l in (W / "notes/FORMS.tsv").read_text().splitlines()[1:]}
    n, fresh, seen, total = collections.Counter(), collections.Counter(), set(), collections.Counter()
    name, *a = sys.argv[1:]
    for cases, records in zip(a[::2], a[1::2]):
        rec = open(records)
        for l in open(cases):
            c = json.loads(l)
            f, k = classes(c)
            two = [json.loads(next(rec)) for _ in range(1 if c.get("profile") else 2)]
            assert all(r["bytes"] == c["bytes"].replace(" ", "") for r in two)
            if f not in known: continue
            key = json.dumps([c["bytes"], c["state"]], sort_keys=True)
            for r in two:
                good = r["group"] != "not-compared"
                total[r["profile"]] += good
                for x in k + ["all of memory compared, stray writes seen"] + (["flags the manual leaves undefined, as sets"] if undefined(f) else []):
                    n[x, f, r["profile"]] += good
                    fresh[x, f, r["profile"]] += good and key not in seen
            if k: seen.add(key)
    with (W / f"results/bench/corner-classes-{name}.csv").open("w") as h:
        w = csv.writer(h, lineterminator="\n")
        w.writerow(["class", "form", "profile", "compared", "compared_different", "H5_minimum", "reached", "doppio_processor_test"])
        for (x, f, p), v in sorted(n.items()):
            need = NEED.get(x, "") if x != "operand counted from rip" or f in ("cmpq m64,r64", "leaq m64,r64", "movq m64,r64") else ""
            w.writerow([x, f, p, v, fresh[x, f, p] if x in NEED else "", need, "" if need == "" else fresh[x, f, p] >= need, "not run or not compared (its docstring)"])
    by = collections.defaultdict(lambda: [0, set()])
    for (x, f, p), v in n.items(): by[x][0] += v; by[x][1].add(f)
    for x, (v, f) in sorted(by.items()): print(f"{x}: {v} compared cases, both profiles added, {len(f)} forms")
    for (x, f, p), v in sorted(fresh.items()):
        if x in NEED and (x[0] != "o" or v >= 100): print("  ", x, "|", f, "|", p, v)
    print("compared:", dict(total))


def undefined(f):
    m = f.split()[0]
    return m[:3] in ("and", "xor", "shl", "shr", "sar", "mul", "div", "bsr") or m[:2] == "or" or m[:4] in ("test", "imul")


main()
