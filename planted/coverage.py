#!/usr/bin/env python3
"""coverage.py NAME=FILE[,FILE...] ...     which forms of notes/FORMS.tsv really ran on both sides

Reads result records (*.jsonl or *.jsonl.gz, as harness/Run.lean writes them). It does not believe the field `form`: the
form is worked out here from the bytes, by a reader written for this script alone. A record counts for a form only if both
models decoded the bytes to the same text and the group is not `not-compared`.
Writes results/bench/coverage-NAME.csv, one row for each form and profile, and prints totals.
"""
import collections, csv, gzip, json, pathlib, sys

W = pathlib.Path(__file__).resolve().parent.parent
CC = "o no b ae e ne be a s ns p np l ge le g".split()
BIN = "add or adc sbb and sub xor cmp".split()
S = {8: "b", 16: "w", 32: "l", 64: "q"}


def form(code):
    """AT&T mnemonic and operand kinds, or None for bytes outside the table."""
    if not code: return None
    b = list(code); o16 = rex = 0
    if b[0] == 0x66: o16 = 1; b.pop(0)
    if b[0] >> 4 == 4: rex = b.pop(0)
    w = 64 if rex & 8 else 16 if o16 else 32
    op = b.pop(0)
    two = op == 0x0F
    if two: op = b.pop(0)
    mod = b[0] >> 6 if b else None
    ext = b[0] >> 3 & 7 if b else None
    E = lambda n: ("r" if mod == 3 else "m") + str(n)
    G = lambda n: f"r{n}"
    s = S[w]
    if two:
        if op >> 4 == 4: return f"cmov{CC[op & 15]}{s} {E(w)},{G(w)}"
        if op >> 4 == 8: return f"j{CC[op & 15]} label"
        if op >> 4 == 9: return f"set{CC[op & 15]} {E(8)}"
        if op >= 0xC8 and op < 0xD0: return f"bswap{s} r{w}"
        return {0x05: lambda: "syscall -", 0x18: lambda: "prefetcht0 m8" if ext == 1 and mod != 3 else None, 0xAF: lambda: f"imul{s} {E(w)},{G(w)}",
                0xB6: lambda: f"movzb{s} {E(8)},{G(w)}", 0xB7: lambda: f"movzw{s} {E(16)},{G(w)}", 0xBD: lambda: f"bsr{s} {E(w)},{G(w)}"}.get(op, lambda: None)()
    if op < 0x40:
        m, k = BIN[op >> 3], op & 7
        n = w if k & 1 else 8
        kinds = {0: f"{G(n)},{E(n)}", 1: f"{E(n)},{G(n)}", 2: f"imm,r{n}"}.get(k >> 1)
        return kinds and f"{m}{S[n]} {kinds}"
    if op >> 3 == 10: return "pushq r64"
    if op >> 3 == 11: return "popq r64"
    if op >> 4 == 7: return f"j{CC[op & 15]} label"
    if op >> 3 == 0x17: return "movabsq imm64,r64" if w == 64 else f"mov{s} imm,r{w}"
    if op in (0x80, 0x81, 0x83):
        n = 8 if op == 0x80 else w
        return f"{BIN[ext]}{S[n]} imm,{E(n)}"
    if op in (0x84, 0x85, 0x88, 0x89, 0x8A, 0x8B, 0x87):
        n = w if op & 1 else 8
        m = "test" if op < 0x86 else "xchg" if op == 0x87 else "mov"
        return f"{m}{S[n]} " + (f"{E(n)},{G(n)}" if op in (0x8A, 0x8B) else f"{G(n)},{E(n)}")
    if op in (0x69, 0x6B): return f"imul{s} imm,{E(w)},{G(w)}"
    if op in (0xA8, 0xA9): n = w if op & 1 else 8; return f"test{S[n]} imm,r{n}"
    if op in (0xC1, 0xD1, 0xD3):
        m = {4: "shl", 5: "shr", 7: "sar"}.get(ext)
        return m and f"{m}{s} " + {0xC1: "imm,", 0xD1: "", 0xD3: "cl,"}[op] + E(w)
    if op in (0xC6, 0xC7): n = w if op & 1 else 8; return f"mov{S[n]} imm,{E(n)}"
    if op in (0xF6, 0xF7):
        n = w if op & 1 else 8
        return f"test{S[n]} imm,{E(n)}" if ext == 0 else {2: "not", 3: "neg", 4: "mul", 6: "div"}.get(ext, "?") + f"{S[n]} {E(n)}"
    if op == 0xFF: return {0: f"inc{s} {E(w)}", 1: f"dec{s} {E(w)}", 6: f"pushq {E(64)}"}.get(ext)
    return {0x63: f"movslq {E(32)},r64", 0x8D: f"lea{s} m{w},r{w}", 0x6A: "pushq imm", 0xC3: "retq -", 0xE8: "callq label", 0xE9: "jmp label", 0xEB: "jmp label"}.get(op)


def main():
    known = ["{} {}".format(*l.split("\t")[:2]) for l in (W / "notes/FORMS.tsv").read_text().splitlines()[1:]]
    for arg in sys.argv[1:]:
        name, files = arg.split("=", 1)
        ran, not_run, label, other, n, main_n = collections.Counter(), collections.Counter(), collections.Counter(), collections.Counter(), 0, collections.Counter()
        for f in files.split(","):
            with (gzip.open if f.endswith(".gz") else open)(f, "rt") as h:
                for l in h:
                    r = json.loads(l); n += 1
                    k = form(bytes.fromhex(r["bytes"]))
                    if r["form"] and k != r["form"].replace("extra ", ""): label[(r["form"], k)] += 1
                    if k not in known: other[k] += 1; continue
                    good = r["ktext"] and r["ktext"] == r["rtext"] and r["group"] != "not-compared"
                    (ran if good else not_run)[k, r["profile"]] += 1
                    if good and r["stratum"] == "main": main_n[k, r["profile"]] += 1
        with (W / f"results/bench/coverage-{name}.csv").open("w") as h:
            w = csv.writer(h, lineterminator="\n"); w.writerow(["form", "profile", "compared", "compared_main", "not_compared"])
            for k in known:
                for p in "intel", "amd": w.writerow([k, p, ran[k, p], main_n[k, p], not_run[k, p]])
        for p in "intel", "amd":
            have = [k for k in known if ran[k, p]]
            print(f"{name} {p}: {len(have)} of {len(known)} forms ran on both sides; missing {[k for k in known if not ran[k, p]]}; least compared {min(ran[k, p] for k in have) if have else 0}, "
                  f"least in main {min(main_n[k, p] for k in have) if have else 0}")
        print(f"{name}: {n} records, {sum(ran.values())} compared, {sum(not_run.values())} not compared, {sum(other.values())} of other forms, label differs from bytes: {label.most_common(5)}")


if __name__ == "__main__":
    main()
