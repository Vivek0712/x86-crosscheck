#!/usr/bin/env python3
"""curve.py --cases N --seeds K [--threads T]      planted errors found against the number of cases

For seeds 1 to K: planted/gen.py makes the cases, `planted` runs them. Writes
  results/bench/planted-first.csv    raw: for each seed and error the number of `main` cases per form after which it is first
                                     caught (the other strata run at a fifth of that number), blank if never
  results/bench/planted-curve.csv    from it: share of errors caught at each number, mean, least and most over the seeds
"""
import argparse, collections, csv, json, os, pathlib, platform, statistics, subprocess, sys

W = pathlib.Path(__file__).resolve().parent.parent
B = W / "build" / f"{platform.system()}-{platform.machine()}"
POINTS = [1, 2, 3, 5, 10, 20, 30, 50, 100, 200, 300, 500, 1000, 2000]


def main():
    p = argparse.ArgumentParser(); p.add_argument("--cases", type=int, default=300); p.add_argument("--seeds", type=int, default=10)
    p.add_argument("--threads", default="4"); p.add_argument("--table-only", action="store_true")
    a = p.parse_args()
    errors = list(csv.DictReader((W / "notes/PLANTED.tsv").open(), delimiter="\t"))
    raw = W / "results/bench/planted-first.csv"
    if not a.table_only:
        with raw.open("w") as f:
            w = csv.writer(f, lineterminator="\n"); w.writerow(["seed", "cases_per_form", "error", "layer", "rare", "cases_run", "acted", "caught", "first_caught_at"])
            for seed in range(1, a.seeds + 1):
                tmp = W / f"build/planted-work/curve-{seed}.jsonl"
                tmp.parent.mkdir(exist_ok=True)
                subprocess.run([sys.executable, str(W / "planted/gen.py"), "--cases", str(a.cases), "--seed", str(seed), "--out", str(tmp)], check=True)
                run = subprocess.Popen([str(B / "planted/planted"), str(tmp)], stdout=subprocess.PIPE, text=True, env=dict(os.environ, LEAN_NUM_THREADS=a.threads))
                seen, first, acted, caught, n = collections.Counter(), {}, collections.Counter(), collections.Counter(), 0
                for l in run.stdout:
                    c = json.loads(l); n += 1
                    i = seen[c["form"], c["stratum"]]; seen[c["form"], c["stratum"]] += 1
                    at = i + 1 if c["stratum"] == "main" else 5 * i + 1
                    for e, h in c["hit"].items():
                        acted[e] += 1
                        if h[:2] != c["base"][:2]:
                            caught[e] += 1
                            first[e] = min(first.get(e, at), at)
                if run.wait():
                    sys.exit("planted failed")
                tmp.unlink()
                for r in errors:
                    e = r["id"]; w.writerow([seed, a.cases, e, r["layer"], r["rare"], n, acted[e], caught[e], first.get(e, "")])
                f.flush(); print("seed", seed, n, "cases,", len(first), "of", len(errors), "caught; not caught:", [r["id"] for r in errors if r["id"] not in first], flush=True)
    rows = list(csv.DictReader(raw.open()))
    top = int(rows[0]["cases_per_form"])
    sets = {"all": lambda r: True, "in the models or decoders": lambda r: "copy" in r["layer"], "of these, rare inputs only": lambda r: "copy" in r["layer"] and r["rare"] == "yes",
            "in the outcome sets": lambda r: "copy" not in r["layer"]}
    with (W / "results/bench/planted-curve.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow(["errors", "number_of_errors", "cases_per_form", "seeds", "mean_share", "least_share", "most_share"])
        for name, ok in sets.items():
            by = collections.defaultdict(list)
            for r in rows:
                if ok(r): by[r["seed"]].append(int(r["first_caught_at"] or 10**9))
            for n in [x for x in POINTS if x <= top]:
                s = [sum(v <= n for v in l) / len(l) for l in by.values()]
                w.writerow([name, len(next(iter(by.values()))), n, len(s), f"{statistics.mean(s):.4f}", f"{min(s):.4f}", f"{max(s):.4f}"])


main()
