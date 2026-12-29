#!/usr/bin/env python3
"""sweep_table.py [NAME ...]        tables from the records of compare/sweep.py (default: sweep encodings)

    results/sweep_by_form.csv           one row for each form
    results/sweep_by_stratum.csv        one row for each form, vendor, stratum and kind of case
    results/sweep_differences.jsonl     one record for each distinct difference: one with the shortest bytes, and how many
    results/sweep_summary.json          totals, H1 and H5 as far as this run can say

A case counts once for each vendor. In sweep_by_form.csv the columns `cases` to `not_compared` hold the strata that count
for H1 (RULES.md, section 6), and the last ones the strata `rights` and `noncanonical`, which do not. A record that
appears twice (same run, form, stratum, seed and number) counts once.
"""
import collections, csv, glob, gzip, hashlib, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import x86enc as X
W = X.W
OUTSIDE = ("rights", "noncanonical")
GROUPS = ["same", "kraken-allows-more", "rattle-allows-more", "conflict", "not-compared"]
CC = {"b": "c", "ae": "nc", "e": "z", "ne": "nz"}


def expected(form):
    """How the printed text of the form begins (notes/TEXT-FORM.md)."""
    mn, ks = form.split(" ")
    c = lambda x: CC.get(x, x)
    if mn in ("jmp", "syscall", "prefetcht0"): return mn
    if mn in ("callq", "retq"): return mn[:-1]
    if mn[0] == "j": return "j" + c(mn[1:])
    if mn.startswith("set"): return f"set{c(mn[3:])}.8"
    if mn == "movslq": return "movsx.64.32"
    if mn == "movabsq": return "mov.64"
    bits = {"b": 8, "w": 16, "l": 32, "q": 64}
    if mn.startswith("movz"): return f"movzx.{bits[mn[5]]}.{bits[mn[4]]}"
    if mn.startswith("cmov"): return f"cmov{c(mn[4:-1])}.{bits[mn[-1]]}"
    return f"{mn[:-1]}.{bits[mn[-1]]}"


def shown(r):
    """What a model allows, without the numbers of this case: the parts in which its end states differ from the other's."""
    if "skip" in r: return "skip"
    return sorted(r["faults"]) + ([f"{len(r['nexts'])} end states"] if r["nexts"] else [])


def reason(j):
    """The kind of a difference. Two differences of one kind have the same forms of answers on both sides."""
    if j["group"] == "not-compared": return j["why"]
    k, r = j["kraken"], j["rattle"]
    out = [f"kraken {'+'.join(shown(k))}", f"rattle {'+'.join(shown(r))}"]
    if k["nexts"] and r["nexts"]:
        cores = lambda s: {json.dumps({x: n[x] for x in n if x != "flagset"}, sort_keys=True): int(n["flagset"], 16) for n in s["nexts"]}
        a, b = cores(k), cores(r)
        if set(b) - set(a): out.append("rattle has other registers or memory")
        if set(a) - set(b): out.append("kraken has other registers or memory")
        both = set(a) & set(b)
        if any(a[c] & ~b[c] for c in both): out.append("kraken has more flag values")
        if any(b[c] & ~a[c] for c in both): out.append("rattle has more flag values")
    return "; ".join(out)


def main():
    names = sys.argv[1:] or ["sweep", "encodings"]
    table, first, many = collections.defaultdict(collections.Counter), {}, collections.Counter()
    seen, repeats, bad_text, frames, tags = set(), 0, [], 0, collections.Counter()
    fault_causes = collections.Counter()
    for name in names:
        for path in sorted(glob.glob(str(W / "results" / name / "part-*.jsonl.gz"))):
            with gzip.open(path, "rt") as f:
                for line in f:
                    j = json.loads(line)
                    form, p, s = j["form"], j["profile"], j["stratum"]
                    # the state of a `same` case is not in the record, so repeats are looked for by seed and number
                    key = hashlib.blake2b(f"{name}|{form}|{s}|{j['seed']}|{j['case']}|{p}|{j['bytes'] if name == 'encodings' else ''}".encode(), digest_size=10).digest()
                    if key in seen: repeats += 1; continue
                    seen.add(key)
                    kind = "encodings" if name == "encodings" else "grid" if j["seed"] == 0 else "random"
                    c = table[form, p, s, kind]
                    c["cases"] += 1; c[j["group"]] += 1
                    if "both-fault" in j["tags"]: c["both_fault"] += 1
                    if "shape-fixed" in j["tags"]: c["shape_fixed"] += 1
                    for t in j["tags"]: tags[t] += 1
                    for text in (j["ktext"], j["rtext"]):
                        if text is None or text.split(" ")[0] != expected(form): bad_text.append((form, j["bytes"], text))
                    if j["ktext"] != j["rtext"]: bad_text.append((form, j["bytes"], j["ktext"], j["rtext"]))
                    if j["group"] != "same" and j["why"] != "syscall":
                        k = (j["group"], p, s, j["ktext"].split(" ")[0], reason(j), " ".join(t for t in j["tags"] if t != "shape-fixed"))
                        many[k] += 1
                        if k not in first or len(j["bytes"]) < len(first[k]["bytes"]): first[k] = dict(j, run=name)
    columns = [g.replace("-", "_") for g in GROUPS]
    forms = [" ".join(f) for f in X.forms()]
    with open(W / "results/sweep_by_stratum.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["form", "vendor", "stratum", "kind", "counts_for_H1", "cases", *columns, "of_same_both_fault", "shape_fixed"])
        for (form, p, s, kind), c in sorted(table.items(), key=lambda x: (forms.index(x[0][0]), x[0][1:])):
            w.writerow([form, p, s, kind, "no" if s in OUTSIDE else "yes", c["cases"], *(c[g] for g in GROUPS), c["both_fault"], c["shape_fixed"]])
    with open(W / "results/sweep_by_form.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["form", "cases", *columns, *(f"{s}_{g}" for s in OUTSIDE for g in ["cases", *columns])])
        for form in forms:
            a = {s: collections.Counter() for s in ("H1", *OUTSIDE)}
            for (x, _, s, _), c in table.items():
                if x == form: a[s if s in OUTSIDE else "H1"].update(c)
            w.writerow([form, *(a[s][g] for s in a for g in ["cases", *GROUPS])])
    with open(W / "results/sweep_differences.jsonl", "w") as f:
        for k, j in sorted(first.items(), key=lambda x: str(x[0])):
            f.write(json.dumps(dict(j, difference=dict(zip(("group", "vendor", "stratum", "instruction", "reason", "tags"), k)), count=many[k]), sort_keys=True) + "\n")

    def total(test):
        c = collections.Counter()
        for k, v in table.items():
            if test(*k): c.update(v)
        return dict({g: c[g] for g in ["cases", *GROUPS]}, both_fault=c["both_fault"])
    pairs = [(form, p) for form in forms for p in ("intel", "amd") if form != "syscall -"]
    compared = lambda form, p, s, kinds=("random",): sum(table[form, p, s, k]["cases"] - table[form, p, s, k]["not-compared"] for k in kinds)
    holes = {}
    for (form, p, s, kind), c in table.items():
        n = c["rattle-allows-more"] + c["conflict"]
        if n and s not in OUTSIDE: holes[f"{form} | {p} | {s}"] = holes.get(f"{form} | {p} | {s}", 0) + n
    short = []
    for form, p in pairs:
        if compared(form, p, "main") < 1000: short.append(f"{form} | {p} | main: {compared(form, p, 'main')}")
        for s in {k[2] for k in list(table) if k[:2] == (form, p)} - {"main", *OUTSIDE}:
            if compared(form, p, s) < 200: short.append(f"{form} | {p} | {s}: {compared(form, p, s)}")
    share = {}
    for form, p in pairs:
        c = total(lambda a, b, s, k: (a, b) == (form, p) and s not in OUTSIDE)
        if 100 * c["not-compared"] >= c["cases"]: share[f"{form} | {p}"] = round(100 * c["not-compared"] / max(1, c["cases"]), 2)
    h5 = {f"{f_} | {p} | {s}": compared(f_, p, s) for p in ("intel", "amd") for f_, s in
          [("cmpq m64,r64", "rip"), ("leaq m64,r64", "rip"), ("movq m64,r64", "rip"), ("divl r32", "divide"), ("divq r64", "divide"), ("bsrl r32,r32", "bsr-zero"), ("bsrq r64,r64", "bsr-zero")]}
    summary = {
        "runs": names, "forms": len({k[0] for k in table}), "pairs_without_syscall": len(pairs), "repeated_records_left_out": repeats,
        "all": total(lambda *k: True), "counting_for_H1_without_syscall": total(lambda f_, p, s, k: s not in OUTSIDE and f_ != "syscall -"),
        "by_vendor_H1_without_syscall": {p: total(lambda f_, q, s, k: q == p and s not in OUTSIDE and f_ != "syscall -") for p in ("intel", "amd")},
        "by_stratum": {s: total(lambda f_, p, t, k: t == s and f_ != "syscall -") for s in sorted({k[2] for k in table})},
        "random_main": total(lambda f_, p, s, k: s == "main" and k == "random" and f_ != "syscall -"),
        "least_cases_of_a_form": min(sum(c["cases"] for k, c in table.items() if k[0] == form) for form in forms),
        "H1_possible_holes": holes, "H1_pairs_below_a_minimum": short, "H1_pairs_with_1_percent_or_more_not_compared": share,
        "H5_compared_cases": h5, "tags": dict(sorted(tags.items())), "text_not_as_the_form_says": len(bad_text), "text_examples": bad_text[:5],
        "distinct_differences": len(first)}
    (W / "results/sweep_summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps({k: v if not isinstance(v, (list, dict)) or len(v) < 25 else f"{len(v)} entries" for k, v in summary.items()}, indent=1))


if __name__ == "__main__":
    main()
