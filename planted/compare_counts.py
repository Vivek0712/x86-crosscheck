#!/usr/bin/env python3
"""compare_counts.py corners|sweep      my count of compared cases (results/bench/coverage-NAME.csv) against theirs

Theirs come from results/corners_by_stratum.csv and results/sweep_by_stratum.csv.
Prints every form and profile where the two counts of compared cases differ.
"""
import collections, csv, pathlib, sys
W = pathlib.Path(__file__).resolve().parent.parent
name = sys.argv[1]
theirs = collections.Counter()
for r in csv.DictReader((W / f"results/{name}_by_stratum.csv").open()):
    if r["form"].startswith("extra") or r.get("uses") == "extra": continue
    theirs[r["form"], r.get("profile") or r["vendor"]] += int(r["cases"]) - int(r.get("not-compared", r.get("not_compared")))
mine = collections.Counter()                 # the sweep's table adds the runs `sweep` and `encodings`
for part in ["sweep", "encodings"] if name == "sweep" else [name]:
    for r in csv.DictReader((W / f"results/bench/coverage-{part}.csv").open()):
        mine[r["form"], r["profile"]] += int(r["compared"])
bad = [(k, mine.get(k, 0), theirs.get(k, 0)) for k in sorted(set(mine) | set(theirs)) if mine.get(k, 0) != theirs.get(k, 0)]
print(f"{name}: mine {sum(mine.values())}, theirs {sum(theirs.values())}; {len(bad)} of {len(mine)} form and profile pairs differ")
for b in bad[:20]: print("  ", *b)
