#!/usr/bin/env python3
"""timing.py [--cases N] [--repeats R]      speed of the harness and of each model

Needs a build of planted/build_planted.py (for RunLib). Raw data, in results/bench/:
  time-form.csv      mode, repeat, form, cases, ns: each model alone and the pair, one thread, measured inside the program
  time-process.csv   start-up time and whole runs of run.sh's program with 1, 2, 4 threads: wall and processor seconds
  machine.csv        load averages read at the start of every step
Made from them:
  speed.csv          cases per second: median, least, most, and half the distance between the quartiles
  cost-per-form.csv  median microseconds per case, for each form and mode
Other jobs run on the machine, so the wall times are upper limits. Processor seconds suffer less.
"""
import argparse, collections, csv, os, pathlib, platform, resource, statistics, subprocess, sys, time

W = pathlib.Path(__file__).resolve().parent.parent
B = W / "build" / f"{platform.system()}-{platform.machine()}"
R = W / "results/bench"
P = B / "planted"
load = []


def note(step):
    load.append([time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), step, *(f"{x:.2f}" for x in os.getloadavg())])


def build():
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [P / "lib", B, W / "src/rattle-x86-model/x86/lean/.lake/build/lib/lean", W / "src/kraken-f354d1e3/.lake/build/lib/lean"])))
    source = W / "bench/BenchRun.lean"
    # lib/ also holds the changed Kraken files; the ones under src/ are needed here, so only RunLib is taken from it.
    only = P / "lib-bench"; only.mkdir(exist_ok=True)
    (only / "RunLib.olean").write_bytes((P / "lib/RunLib.olean").read_bytes())
    env["LEAN_PATH"] = env["LEAN_PATH"].replace(str(P / "lib"), str(only), 1)
    subprocess.run(["lean", "-R", W / "bench", "-c", P / "BenchRun.c", source], env=env, check=True)
    subprocess.run(["leanc", "-c", "-O2", "-DNDEBUG", "-o", P / "BenchRun.o", P / "BenchRun.c"], check=True)
    subprocess.run(["leanc", "-c", "-O2", "-DNDEBUG", "-o", P / "RunLib.o", P / "RunLib.c"], check=True)
    subprocess.run(["leanc", "-o", P / "bench", *[o for o in sorted(B.glob("*.o")) if o.stem != "Run"], P / "RunLib.o", P / "BenchRun.o"], check=True)


def timed(cmd, threads):
    before, t = resource.getrusage(resource.RUSAGE_CHILDREN), time.monotonic()
    subprocess.run([str(c) for c in cmd], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=dict(os.environ, LEAN_NUM_THREADS=str(threads)))
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.monotonic() - t, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime


def spread(v):
    q = statistics.quantiles(v, n=4) if len(v) > 1 else [v[0]] * 3
    return statistics.median(v), min(v), max(v), (q[2] - q[0]) / 2


def main():
    p = argparse.ArgumentParser(); p.add_argument("--cases", type=int, default=20); p.add_argument("--repeats", type=int, default=7)
    a = p.parse_args(); R.mkdir(parents=True, exist_ok=True); build()
    cases = W / "build/planted-work/bench.jsonl"; cases.parent.mkdir(exist_ok=True)
    subprocess.run([sys.executable, W / "planted/gen.py", "--cases", str(a.cases), "--seed", "77", "--out", cases], check=True)
    n = sum(1 for _ in cases.open())
    empty = cases.with_name("empty.jsonl"); empty.write_text("")
    rows = []
    for r in range(a.repeats):
        note("process runs")
        for _ in range(3):
            rows.append(["start-up", 1, r + 1, 0, *timed([B / "crosscheck", empty], 1)])
        for threads in 1, 2, 4:
            rows.append(["pair --fast", threads, r + 1, n, *timed([B / "crosscheck", "--fast", cases], threads)])
        rows.append(["pair full read-back", 4, r + 1, n, *timed([B / "crosscheck", cases], 4)])
    with (R / "time-process.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow(["what", "threads", "repeat", "cases", "wall_s", "cpu_s"])
        w.writerows([*x[:4], f"{x[4]:.4f}", f"{x[5]:.4f}"] for x in rows)
    note("in-program start")
    with (R / "time-form.csv").open("w") as f:
        subprocess.run([P / "bench", cases, str(a.repeats)], check=True, stdout=f)
    note("in-program end")
    with (R / "machine.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow(["time", "step", "load_1min", "load_5min", "load_15min"]); w.writerows(load)
    total, per = collections.defaultdict(lambda: [0, 0]), collections.defaultdict(list)
    for r in csv.DictReader((R / "time-form.csv").open()):
        t = total[r["mode"], r["repeat"]]; t[0] += int(r["cases"]); t[1] += int(r["ns"])
        per[r["form"], r["mode"]].append(int(r["ns"]) / int(r["cases"]) / 1000)
    with (R / "speed.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow(["what", "threads", "clock", "unit", "repeats", "cases", "median", "least", "most", "half_quartile_range"])
        by = collections.defaultdict(list)
        for (m, _), (c, ns) in total.items():
            if m != "empty": by[m, c].append(c / ns * 1e9)
        for (m, c), v in by.items(): w.writerow([m, 1, "inside", "cases/s", len(v), c, *(f"{x:.1f}" for x in spread(v))])
        by = collections.defaultdict(list)
        for what, th, _, c, wall, cpu in rows:
            by[what, th, "wall", c].append(c / wall if c else wall * 1000); by[what, th, "cpu", c].append(c / cpu if c else cpu * 1000)
        for (m, th, k, c), v in by.items(): w.writerow([m, th, k, "cases/s" if c else "ms", len(v), c, *(f"{x:.1f}" for x in spread(v))])
    with (R / "cost-per-form.csv").open("w") as f:
        modes = ["kraken-fast", "kraken-full", "rattle-intel", "rattle-amd", "pair-fast"]
        w = csv.writer(f, lineterminator="\n"); w.writerow(["form", *[f"{m}_us" for m in modes], "pair-fast_least_us", "pair-fast_most_us"])
        for form in dict.fromkeys(k[0] for k in per):
            w.writerow([form, *(f"{statistics.median(per[form, m]):.1f}" for m in modes), f"{min(per[form, 'pair-fast']):.1f}", f"{max(per[form, 'pair-fast']):.1f}"])
    print((R / "speed.csv").read_text())


main()
