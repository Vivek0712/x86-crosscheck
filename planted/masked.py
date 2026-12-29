#!/usr/bin/env python3
"""masked.py NAME        why some cases in which a planted error acted did not show it

`same` means that the two sets are equal. So if an error acts, the unchanged group was `same` and the group stays `same`,
then the error did not change the set (class `no effect`: for example a flipped flag that is undefined, or a load from an
unmapped page before a store to it that faults anyway). If the unchanged group was not `same`, the error can hide behind the
difference that was there already (`hidden`). Reads build/planted-work/NAME.pl, writes results/planted/NAME-uncaught.csv.
"""
import collections, csv, json, pathlib, sys
W = pathlib.Path(__file__).resolve().parent.parent
name = sys.argv[1]
n, seen = collections.defaultdict(collections.Counter), collections.defaultdict(set)
for l in open(W / f"build/planted-work/{name}.pl"):
    c = json.loads(l)
    for e, h in c["hit"].items():
        k = "caught" if h[:2] != c["base"][:2] else "no effect" if c["base"][:2] == ["s", "s"] else "hidden"
        n[e][k, c["stratum"]] += 1; seen[e, c["form"]].add(k)
with (W / f"results/planted/{name}-uncaught.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n"); w.writerow(["error", "stratum", "caught", "no_effect", "hidden"])
    for e in sorted(n):
        for s in sorted({s for _, s in n[e]}): w.writerow([e, s, *(n[e][k, s] for k in ("caught", "no effect", "hidden"))])
total = collections.Counter()
for v in n.values():
    for (k, _), x in v.items(): total[k] += x
print(f"{name}: of {sum(total.values())} times an error acted: {dict(total)}")
print("  hidden, by stratum:", dict(sum((collections.Counter({s: x for (k, s), x in v.items() if k == "hidden"}) for v in n.values()), collections.Counter())))
pairs = [(e, f) for (e, f), k in seen.items() if "caught" not in k]
hid = sorted((e, f) for e, f in pairs if "hidden" in seen[e, f])
print(f"  pairs of error and form: {len(seen)}, never caught {len(pairs)}, of these with a hidden case {len(hid)}: {hid}")
