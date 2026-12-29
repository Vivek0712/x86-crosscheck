#!/usr/bin/env python3
"""summary.py      results/planted/summary.csv: one row for each planted error, with the cases that caught it in each case set

`own`, `sweep` and `corners` are the sets of planted/run_planted.sh. The later option --rsp-base is not counted here."""
import csv, pathlib
W = pathlib.Path(__file__).resolve().parent.parent
sets = ["own", "sweep", "corners"]
table = {s: {r["id"]: r for r in csv.DictReader((W / f"results/planted/{s}.tsv").open(), delimiter="\t")} for s in sets}
planted = list(csv.DictReader((W / "notes/PLANTED.tsv").open(), delimiter="\t"))
good = {s: {e for e, r in table[s].items() if int(r["caught_as_expected"])} for s in sets}
with (W / "results/planted/summary.csv").open("w") as f:
    w = csv.writer(f, lineterminator="\n")
    w.writerow(["error", "side", "layer", "category", "rare", "real_source", "description", *(f"caught_{s}" for s in sets), "caught_as_expected_in_any"])
    for r in planted:
        w.writerow([*(r[k] for k in ("id", "side", "layer", "category", "rare", "real_source", "description")),
                    *(table[s][r["id"]]["caught"] for s in sets), "yes" if any(r["id"] in good[s] for s in sets) else "no"])
for s in sets: print(f"{s}: {len(good[s])} of {len(planted)}; missed {[r['id'] for r in planted if r['id'] not in good[s]]}")
print(f"in any of the three: {len(set.union(*good.values()))} of {len(planted)}")
