#!/usr/bin/env python3
"""Runs the corner cases of gen_corners.py in both models, counts them by form, and explains every difference.

  corners.py run [--seed N] [--count N] [--parts N]   makes and runs the cases    -> results/corners/raw-I.jsonl.gz, manifest.json
  corners.py table       counts by form and class (results/corners_by_form.csv, the columns of sweep_by_form.csv and `class`),
                         by vendor and stratum too (results/corners_by_stratum.csv), and results/corners/summary.json
  corners.py minimise    one small case for each cause, group, vendor and form -> results/corners/minimal.jsonl
  corners.py check       plants wrong answers in the minimal cases; `causes` must explain none of them
  corners.py all         the four in turn (about four minutes on four threads)

`table` gives each record that is not `same` its causes with `causes` below. A cause is a test on the state and on the two
outcome sets, written from the two sources; CAUSES names the lines. A record that no test explains is printed as
UNEXPLAINED, and the exit status is 1. The exit status is also 1 if a decoder read other text than the generator meant.
"""
import collections, csv, gzip, hashlib, json, os, pathlib, platform, subprocess, sys, tempfile

import gen_corners as gen

W = pathlib.Path(__file__).resolve().parent.parent
OUT = W / "results/corners"
KS, RI = "Kraken/X64/Semantics.lean", "X86/"
REGS = gen.R64

# id: (title, Kraken's line, Rattle's line, Rattle's choice or rule, in Chip/Standing.lean, suspected cause)
CAUSES = {
    "bsr-upper": ("32-bit bsr of zero may clear the upper half of its destination", f"{KS}:801", RI + "Insn/General/BitOps.lean:53",
                  "choice zeroScanClearsUpperHalf", "Intel only; never on the Intel chips tested", "by-design"),
    "bsr-flags": ("bsr leaves CF AF SF OF PF open in Kraken; Rattle's Intel profile clears CF AF SF OF, or keeps all but ZF",
                  f"{KS}:799", RI + "Insn/General/BitOps.lean:56-63", "choice scanKeepsFlags, and no quirk scanFreesFlags",
                  "keeping them: Intel only, never on the Intel chips tested", "by-design"),
    "write-right": ("a write to a page without the right to write", f"{KS}:282-287, 865 and 479; Kraken/Effects.lean:43-60", RI + "Insn/ReadWrite.lean:237, Sem/Access.lean",
                    "page fault", "-", "by-design"),
    "shift-zero-store": ("a shift of memory by zero may skip its store, so it need not fault", f"{KS}:683", RI + "Insn/General/Shift.lean:60",
                         "choice shiftByZeroSkipsStore", "never on any chip tested", "by-design"),
    "address": ("a data or stack address that is not canonical", f"{KS}:254-292", RI + "Sem/Segmentation.lean:77", "#GP, or #SS through rsp and rbp", "-", "by-design"),
    "target": ("a jump, call or return to an address that is not canonical", f"{KS}:862-871", RI + "Sem/Stack.lean:64-71", "#GP at the jump", "-", "by-design"),
    "cmov-skip": ("cmov with a false condition may skip its load, so a bad address need not fault", f"{KS}:506-509", RI + "Insn/General/Move.lean:69",
                  "choice cmovSkipsLoad", "AMD only; never on the AMD chips tested", "by-design"),
    "narrow-shift-carry": ("CF after a 16-bit shift by 16 or more is open in Kraken and fixed in Rattle's AMD profile", f"{KS}:686 and 695", RI + "Insn/General/Shift.lean:34",
                           "quirk longShiftFreesCarry, Intel only", "-", "by-design"),
}
SKIPS = {"budget": "more paths than the budget of 20,000", "bswap16": "Kraken leaves a whole register open", "syscall": "Doppio uses its own contract",
         "bytes": "Doppio's decoder has no meaning for the bytes"}


def canonical(a): return a < 2**47 or a >= 2**64 - 2**47


def number(x): return int(x, 16)


def causes(r):
    """Names in CAUSES or SKIPS. Empty if nothing explains the record."""
    if r["why"]:
        return {"incomplete": ["budget"], "tooWide": ["bswap16"], "syscall": ["syscall"],
                "undecodable": ["bytes"] if r["ktext"] is None else []}.get(r["why"], [])
    k, x, name = r["kraken"], r["rattle"], r["ktext"].split(" ")[0]
    op, amd, tags = name.split(".")[0], r["profile"] == "amd", r["tags"]
    core = lambda n: json.dumps({a: b for a, b in n.items() if a != "flagset"}, sort_keys=True)
    ks = {core(n): number(n["flagset"]) for n in k["nexts"]}
    new = [n for n in x["nexts"] if core(n) not in ks]                                  # end states that only Rattle has
    more = [n for n in x["nexts"] if core(n) in ks and number(n["flagset"]) & ~ks[core(n)]]
    less = any(ks[core(n)] & ~number(n["flagset"]) for n in x["nexts"] if core(n) in ks)
    found, cmov = [], op.startswith("cmov")
    dst = r["ktext"].split(" ")[1].rstrip(",") if " " in r["ktext"] else ""
    if op == "bsr" and not amd and not x["faults"] and not more:
        full = next((q for i, q in enumerate(REGS) if gen.regtext(("r", i), 32) == dst), None)
        cut = lambda n: dict(n, regs=dict(n["regs"], **{full: hex(number(n["regs"][full]) % 2**32)}))
        if new and name == "bsr.32" and {core(n) for n in new} <= {core(cut(n)) for n in k["nexts"]}: found.append("bsr-upper")
        elif new: return []
        both = sum(number(n["flagset"]) for n in k["nexts"][:1])
        if any(both & ~number(n["flagset"]) for n in x["nexts"]): found.append("bsr-flags")
        return found
    if op in ("shl", "shr") and name.endswith(".16") and amd and less and not (new or more or x["faults"] or k["faults"]): return ["narrow-shift-carry"]
    if new or more or less and not x["faults"] and not k["faults"]:
        if not (cmov and amd and k["faults"] and not more): return []
    if cmov and amd and x["nexts"] and x["faults"] == ["memory"]:                       # both a fault and an end state
        w, before, after = int(name.split(".")[1]), r["state"]["regs"], x["nexts"][0]
        full = next(q for i, q in enumerate(REGS) if gen.regtext(("r", i), w) == dst)
        kept = dict(before, **{full: hex(number(before[full]) % 2**32)}) if w == 32 else before
        if len(x["nexts"]) > 1 or after["regs"] != kept or after["changed"]: return []  # the register must be as if not taken
        found.append("cmov-skip")
        if k["faults"] == ["memory"] and not k["nexts"]: return found
    if op in ("shl", "shr", "sar") and "[" in r["ktext"].split(",")[0] and x["nexts"] and x["faults"]: found.append("shift-zero-store")
    if x["faults"] != ["memory"] or k["faults"] not in ([], ["divide"]): return []
    if "rattle-pf" in tags:
        return found + ["write-right"] if any("w" not in p["perm"] for p in r["state"]["mem"]) else []
    if op in ("jmp", "call", "ret") or op[0] == "j":
        if any(not canonical(number(n["rip"])) for n in k["nexts"]) and "rattle-gp" in tags: return found + ["target"]
    bad = any(p for p in r["state"]["mem"] if not canonical(number(p["base"])))
    return found + ["address"] if bad and ("rattle-gp" in tags or "rattle-ss" in tags) else []


def program(cases, out, *options):
    done = subprocess.run([W / "run.sh", *options, "--out", out, cases], stderr=subprocess.PIPE, text=True)
    if done.returncode: sys.exit(f"run.sh failed: {done.stderr}")
    return done.stderr.strip().splitlines()[-1]


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""): h.update(block)
    return h.hexdigest()


def run(seed, count, parts):
    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.glob("raw-*.jsonl.gz"): old.unlink()
    files = ["compare/gen_corners.py", "notes/FORMS.tsv"] + [f"harness/{m}.lean" for m in ("Common", "DoppioDecode", "KrakenSide", "RattleSide", "Run")]
    note = {"seed": seed, "count": count, "parts": parts, "system": platform.system(), "machine": platform.machine(),
            "sources": {f: sha(W / f) for f in files}, "cases": {}, "raw": {}}
    every, seen, repeats = list(gen.generate(seed, count, None)), set(), set()
    for c in every:
        k = hashlib.sha256(json.dumps([c["bytes"], c["state"]]).encode()).digest()
        if k in seen: repeats.add(c["case"])
        seen.add(k)
    note["different_cases"], note["repeated_cases"] = len(seen), len(repeats)
    with tempfile.TemporaryDirectory(dir=OUT) as t:
        for i in range(parts):
            cases, raw = pathlib.Path(t) / "cases.jsonl", pathlib.Path(t) / "raw.jsonl"
            mine = every[i::parts]
            cases.write_text("".join(json.dumps(c, separators=(",", ":")) + "\n" for c in mine))
            print(f"part {i}: {len(mine)} cases, both profiles: {program(cases, raw)}", flush=True)
            note["cases"][f"{i}/{parts}"], note["raw"][f"raw-{i}.jsonl"] = sha(cases), sha(raw)
            with open(raw) as f, gzip.GzipFile(OUT / f"raw-{i}.jsonl.gz", "wb", mtime=0) as g:
                for l, c in zip(f, (c for c in mine for _ in range(2))):
                    r = json.loads(l)
                    if (r["case"], r["bytes"]) != (c["case"], c["bytes"]): sys.exit("results are not in the order of the cases")
                    g.write(l.replace('{', '{"class":"%s","meant":%s,"repeat":%s,' % (c["class"], json.dumps(c["text"]), json.dumps(c["case"] in repeats)), 1).encode())
    note["lean"] = subprocess.run(["lean", "--version"], capture_output=True, text=True).stdout.strip()
    (OUT / "manifest.json").write_text(json.dumps(note, indent=1) + "\n")


def records():
    for p in sorted(OUT.glob("raw-*.jsonl.gz")):
        with gzip.open(p, "rt") as f:
            for l in f: yield json.loads(l)


def table():
    uses = {" ".join(l.split("\t")[:2]): int(l.split("\t")[2]) for l in (W / "notes/FORMS.tsv").read_text().splitlines()[1:]}
    rows, bad, kinds, examples, h5 = {}, 0, collections.Counter(), collections.defaultdict(set), collections.Counter()
    decoders = {}
    for r in records():
        key = (r["form"], r["profile"], r["stratum"], r["class"])
        c = rows.setdefault(key, collections.Counter())
        c["cases"] += 1; c[r["group"]] += 1
        for t in ("both-fault", "kraken-refuses", "shape-fixed", "decode-differs", "kraken-frame", "rattle-frame"): c[t] += t in r["tags"]
        if r["meant"] is not None and not r["meant"] == r["ktext"] == r["rtext"]:
            bad += 1; print("TEXT", r["form"], r["bytes"], r["meant"], r["ktext"], r["rtext"])
        if r["class"] == "decoding": decoders[r["form"][13:], r["profile"]] = dict(bytes=r["bytes"], kraken=r["ktext"], rattle=r["rtext"], group=r["group"])
        if r["group"] != "same":
            why = causes(r)
            if not why:
                bad += 1; print("UNEXPLAINED", json.dumps(r)[:1500])
            c.update(why)
            k = (r["profile"], r["stratum"], r["group"], "+".join(why))
            kinds[k] += 1; examples[k].add(r["form"])
        if not r["form"].startswith("extra") and r["group"] != "not-compared" and not r["repeat"]:
            row = {"divide-zero": "div by zero", "divide-overflow": "div overflow", "bsr-zero": "bsr of zero"}.get(r["class"]) or \
                ("rip" if r["stratum"] == "rip" and uses.get(r["form"]) and r["form"] in ("cmpq m64,r64", "leaq m64,r64", "movq m64,r64") else None)
            if row: h5[f"{row}: {r['form']}, {r['profile']}"] += 1
    names, groups = list(CAUSES), ["same", "kraken-allows-more", "rattle-allows-more", "conflict", "not-compared"]
    outside = ("rights", "noncanonical")
    columns = [g.replace("-", "_") for g in groups]
    with open(W / "results/corners_by_stratum.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["form", "vendor", "stratum", "class", "counts_for_H1", "uses_in_binary", "cases", *columns, "of_same_both_fault", "kraken_refuses", "shape_fixed", *names])
        for (form, vendor, stratum, cls), c in sorted(rows.items()):
            w.writerow([form, vendor, stratum, cls, "no" if stratum in outside or form.startswith("extra") else "yes", uses.get(form, 0), c["cases"],
                        *(c[g] for g in groups), c["both-fault"], c["kraken-refuses"], c["shape-fixed"], *(c[n] for n in names)])
    header = ["form", "cases", *columns, *(f"{s}_{g}" for s in outside for g in ["cases", *columns])]
    sweep = W / "results/sweep_by_form.csv"
    if sweep.exists() and sweep.read_text().splitlines()[0].split(",") != header:
        bad += 1; print("sweep_by_form.csv has other columns now")
    by = collections.defaultdict(collections.Counter)
    for (form, _, stratum, cls), c in rows.items(): by[form, cls, stratum if stratum in outside else "H1"].update(c)
    with open(W / "results/corners_by_form.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow([*header, "class"])
        for form, cls in sorted({k[:2] for k in by}):
            w.writerow([form, *(by[form, cls, s][g] for s in ("H1", *outside) for g in ["cases", *groups]), cls])
    def total(pick):
        t = collections.Counter()
        for (form, *_), c in rows.items():
            if pick(form): t.update({k: c[k] for k in ("cases", "same", "both-fault", "kraken-allows-more", "rattle-allows-more", "conflict", "not-compared",
                                                      "decode-differs", "kraken-frame", "rattle-frame")})
        return dict(t)
    mine = {f for f, *_ in rows if not f.startswith("extra")}
    summary = {"note": "Chosen cases. They are not a random sample, and no bound follows from them. A case under two profiles counts twice.",
               "binary_forms": len(mine), "forms_without_a_case": sorted(set(uses) - mine), "binary": total(lambda f: f in mine),
               "extra": total(lambda f: f not in mine), "unexplained_or_wrong_text": bad, "h5": dict(sorted(h5.items())),
               "differences": [dict(zip(("profile", "stratum", "group", "causes"), k), records=n, binary_forms=sorted(examples[k] & mine),
                                    extra_forms=len(examples[k] - mine)) for k, n in sorted(kinds.items())],
               "causes": {k: dict(zip(("title", "kraken", "rattle", "rule", "standing", "suspected"), v)) for k, v in CAUSES.items()} | SKIPS
               if sys.version_info >= (3, 9) else {}, "decoding": [dict(what=a, profile=b, **d) for (a, b), d in sorted(decoders.items())]}
    (OUT / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    for k in ("binary", "extra"): print(k, summary[k])
    for d in summary["differences"]: print(f"{d['records']:6} {d['profile']:5} {d['stratum']:12} {d['group']:18} {d['causes']:28} {len(d['binary_forms'])} forms, {d['extra_forms']} extra")
    for k, n in summary["h5"].items(): print(f"H5 {k}: {n}")
    print("unexplained or wrong text:", bad)
    return bad


# ---- Minimal cases -----------------------------------------------------------------------------------------------------

def smaller(c, n):
    """Try n of making a case smaller, or None if there is no such try. `c` is not changed."""
    c = json.loads(json.dumps(c)); s = c["state"]
    if n < 64:
        r, how = REGS[n // 4], n % 4
        v = number(s["regs"][r])
        new = [0, v & 2**32 - 1, v & ~(2**32 - 1), 1 << v.bit_length() - 1 if v else 0][how]
        if new == v: return None
        s["regs"][r] = hex(new)
        return c
    n -= 64
    if n == 0:
        if not s["flags"]: return None
        s["flags"] = 0
        return c
    n -= 1
    pages = s["mem"]
    if n // 3 >= len(pages): return None
    p, how = pages[n // 3], n % 3
    if how == 0: pages.remove(p)
    elif how == 1:
        if not p["over"]: return None
        p["over"] = []
    else:
        if not p["fill"]: return None
        p["fill"] = 0
    return c


def minimise():
    pick = {}
    for r in records():
        if r["group"] in ("same", "not-compared"): continue
        key = ("+".join(causes(r)), r["group"], r["profile"], r["form"])
        size = sum(len(p["over"]) for p in r["state"]["mem"]) + sum(v != "0x0" for v in r["state"]["regs"].values()) + 50 * len(r["state"]["mem"])
        if key not in pick or size < pick[key][0]: pick[key] = (size, r)
    keys, now = list(pick), [dict((k, r[k]) for k in ("form", "profile", "stratum", "seed", "case", "bytes", "state", "class")) for _, r in pick.values()]
    print(len(now), "kinds of difference, by cause, group, profile and form")

    def ask(cases):
        with tempfile.TemporaryDirectory(dir=OUT) as t:
            a, b = pathlib.Path(t) / "a", pathlib.Path(t) / "b"
            a.write_text("".join(json.dumps(c) + "\n" for c in cases)); program(a, b)
            return [json.loads(l) for l in open(b)]

    def good(key, r): return r["group"] == key[1] and "+".join(causes(r)) == key[0]
    last = 64 + 1 + 9
    for sweep in range(2):
        changed = 0
        for n in range(last):
            tries = [(i, t) for i, c in enumerate(now) for t in [smaller(c, n)] if t]
            for (i, t), r in zip(tries, ask([t for _, t in tries]) if tries else []):
                if good(keys[i], r): now[i] = t; changed += 1
        print(f"pass {sweep + 1}: {changed} steps kept", flush=True)
        if not changed: break
    final = ask(now)
    if not all(good(k, r) for k, r in zip(keys, final)): sys.exit("a minimal case does not show its difference")
    with open(OUT / "minimal.jsonl", "w") as f:
        for k, c, r in sorted(zip(keys, now, final), key=lambda x: x[0]):
            f.write(json.dumps(dict(causes=k[0].split("+"), from_case=c["case"], **{"class": c["class"]}, from_stratum=c["stratum"],
                                    **{a: b for a, b in r.items() if a != "stratum"})) + "\n")
    print("results/corners/minimal.jsonl:", len(final), "cases, each run again")


def check():
    """Wrong answers for each minimal case. Each must be left without a cause, or the explanations would hide errors."""
    n = missed = 0
    for l in open(OUT / "minimal.jsonl"):
        r = json.loads(l)
        base = (r["kraken"]["nexts"] or [dict(regs=r["state"]["regs"], rip="0x401003", df=False, changed=[], frame=True, flagset="0x1")])[0]
        other = next(q for q in REGS if q not in ("rsp",) and gen.regtext(("r", REGS.index(q)), 64)[1:] not in r["ktext"])
        wrong = {"rip": dict(base, rip=hex(number(base["rip"]) ^ 1)), "frame": dict(base, frame=False),
                 "memory": dict(base, changed=base["changed"] + [["0x30018", 1]]), "register": dict(base, regs=dict(base["regs"], **{other: "0x99"})),
                 "direction flag": dict(base, df=True)}
        tries = [(k, r["rattle"]["nexts"] + [v], r["rattle"]["faults"]) for k, v in wrong.items()] + \
            [("divide fault", r["rattle"]["nexts"], r["rattle"]["faults"] + ["divide"]), ("other fault", r["rattle"]["nexts"], r["rattle"]["faults"] + ["other:debug"])]
        full = 2**64 - 1
        if r["kraken"]["nexts"] and number(base["flagset"]) != full: tries.append(("a flag", [dict(base, flagset=hex(full))], r["rattle"]["faults"]))
        for what, nexts, faults in tries:
            n += 1
            got = causes(dict(r, rattle=dict(r["rattle"], nexts=nexts, faults=faults)))
            if got: missed += 1; print("NOT CAUGHT", what, r["form"], r["profile"], got)
    print(f"check: {n} wrong answers, {missed} of them explained away")
    return missed


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("what", choices=["run", "table", "minimise", "check", "all"])
    p.add_argument("--seed", type=int, default=20261229)
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--parts", type=int, default=4)
    a = p.parse_args()
    bad = 0
    if a.what in ("run", "all"): run(a.seed, a.count, a.parts)
    if a.what in ("table", "all"): bad = table()
    if a.what in ("minimise", "all"): minimise()
    if a.what in ("check", "all"): bad += check()
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
