#!/usr/bin/env python3
"""sweep.py [--name NAME] [--jobs J] [--read-all] [options of gen_sweep.py]

Makes the cases (gen_sweep.py), runs both models on them (run.sh --fast) and keeps every record:

    results/NAME/part-K.jsonl.gz    one line for each case and vendor, as harness/Common.lean writes it
    results/NAME/run.json           options, versions, hashes of the harness, of the cases and of the records

--read-all reads every mapped byte back in every case (rule change C6), in place of --fast.

The cases are not kept: the generator, its options and their SHA-256 are enough to make them again, and every record that
is not `same` holds its state. A sample of cases also runs without --fast, with every mapped byte read back; the two
outputs have to be equal (RULES.md, section 2). Then run compare/sweep_table.py.
"""
import gzip, hashlib, json, os, pathlib, platform, subprocess, sys, time
W = pathlib.Path(__file__).resolve().parent.parent


def sha(path): return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def option(args, name, default):
    if name in args:
        k = args.index(name); v = args[k + 1]; del args[k:k + 2]
        return v
    return default


def main():
    args = sys.argv[1:]
    if "-h" in args or "--help" in args: sys.exit(__doc__)
    name, jobs = option(args, "--name", "sweep"), int(option(args, "--jobs", "4"))
    read_all = "--read-all" in args
    if read_all: args.remove("--read-all")
    out = W / "results" / name
    out.mkdir(parents=True, exist_ok=True)
    for old in out.glob("part-*.jsonl.gz"): old.unlink()
    subprocess.run([W / "run.sh", "--bytes", "90"], check=True, stdout=subprocess.DEVNULL)      # build once
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    gen = [sys.executable, W / "compare/gen_sweep.py", *args]
    start, running = time.time(), []
    for k in range(jobs):
        cases = W / "build/sweep" / f"{name}-{k}.jsonl"
        cases.parent.mkdir(parents=True, exist_ok=True)
        with open(cases, "wb") as f: running.append(subprocess.Popen(gen + ["--part", f"{k}/{jobs}"], stdout=f))
    if any(p.wait() for p in running): sys.exit("the generator failed")
    made = time.time()
    running = [subprocess.Popen([W / "run.sh", *([] if read_all else ["--fast"]), "--out", W / "build/sweep" / f"{name}-{k}.out", W / "build/sweep" / f"{name}-{k}.jsonl"],
                                stderr=subprocess.PIPE, text=True, env=env) for k in range(jobs)]
    notes = [p.communicate()[1].strip().splitlines()[-1] for p in running]
    if any(p.returncode for p in running): sys.exit(f"a run failed: {notes}")
    done = time.time()
    info = {"name": name, "options": args, "read_all": read_all, "jobs": jobs, "seconds_generate": round(made - start, 1), "seconds_run": round(done - made, 1),
            "system": f"{platform.system()} {platform.machine()}", "lean": (W / "build" / f"{platform.system()}-{platform.machine()}" / "lean-version").read_text().strip(),
            "sources_sha256": {str(p.relative_to(W)): sha(p) for p in [*(W / "harness" / f"{m}.lean" for m in ("Common", "DoppioDecode", "KrakenSide", "RattleSide", "Run")),
                                                                      W / "compare/gen_sweep.py", W / "compare/x86enc.py", W / "notes/FORMS.tsv"]},
            "parts": []}
    sample = []
    for k in range(jobs):
        cases, plain = W / "build/sweep" / f"{name}-{k}.jsonl", W / "build/sweep" / f"{name}-{k}.out"
        target = out / f"part-{k}.jsonl.gz"
        with open(plain, "rb") as f, gzip.GzipFile(target, "wb", mtime=0) as g:
            while b := f.read(1 << 22): g.write(b)
        lines = cases.read_bytes().splitlines(keepends=True)
        step = max(1, len(lines) * jobs // 2000)
        chosen = {n: l for n, l in enumerate(lines) if n % step == 0 and b'"stratum":"shape"' not in l}
        with open(plain, "rb") as f: records = [l for n, l in enumerate(f) if n // 2 in chosen]
        sample.append((b"".join(chosen.values()), b"".join(records)))
        info["parts"].append({"cases": len(lines), "cases_sha256": sha(cases), "records_sha256": sha(plain), "counts": notes[k]})
        cases.unlink(); plain.unlink()
    full = subprocess.run([W / "run.sh", "-"], input=b"".join(c for c, _ in sample), check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout
    info["read_back_sample"] = sum(c.count(b"\n") for c, _ in sample)
    info["read_back_equal"] = full == b"".join(r for _, r in sample)
    (out / "run.json").write_text(json.dumps(info, indent=1) + "\n")
    print(json.dumps(info, indent=1))
    sys.exit(not info["read_back_equal"])


if __name__ == "__main__":
    main()
