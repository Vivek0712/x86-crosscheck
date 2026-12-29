"""Tests of run.sh: the hand cases of RattleSideTest.lean, random variations of them, records run again, bad input.

This checks the runner. It is not a run for any hypothesis. Writes results/smoke/. Exit status 0 if all checks pass.
"""
import collections, json, os, pathlib, platform, random, subprocess, sys, time

W = pathlib.Path(__file__).resolve().parent.parent
OUT = W / "results/smoke"
SEED, VARIATIONS = 20261229, 20
EDGES = [0, 1, 2, 3, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 2**63 - 1, 2**63, 2**64 - 1]
bad = []


def check(name, ok, note=""):
    print(("ok    " if ok else "FAIL  ") + name + (f": {note}" if note else ""))
    if not ok:
        bad.append(name)


def run(args, lines=None):
    text = None if lines is None else "".join(l if isinstance(l, str) else json.dumps(l) + "\n" for l in lines)
    r = subprocess.run([W / "run.sh", *args], input=text, capture_output=True, text=True)
    return r.returncode, r.stdout.splitlines(), r.stderr.strip().splitlines()


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{W}/src/rattle-x86-model/x86/lean/.lake/build/lib/lean:{W}/harness")
    cases = subprocess.run(["lean", "--run", "RattleSideTest.lean", "--cases"], cwd=W / "harness", env=env,
                           capture_output=True, text=True, check=True).stdout.splitlines()
    (OUT / "hand-cases.jsonl").write_text("\n".join(cases) + "\n")
    cases = [json.loads(c) for c in cases]

    code, full, note = run(["-"], cases)
    (OUT / "hand-out.jsonl").write_text("\n".join(full) + "\n")
    check("hand cases run", code == 0 and len(full) == 2 * len(cases), note[-1])
    check("the same with --fast", run(["--fast", "-"], cases)[1] == full, f"{len(cases)} cases")
    check("the same a second time", run(["-"], cases)[1] == full)
    build = W / "build" / f"{platform.system()}-{platform.machine()}"
    models = [W / "src/rattle-x86-model/x86/lean/.lake/build/lib/lean", W / "src/kraken-f354d1e3/.lake/build/lib/lean", build]
    slow = subprocess.run(["lean", "--run", "Run.lean", "--fast", OUT / "hand-cases.jsonl"], cwd=W / "harness", text=True,
                          env=dict(os.environ, LEAN_PATH=":".join(map(str, models))), capture_output=True)
    check("the same in Lean's interpreter", slow.returncode == 0 and slow.stdout.splitlines() == full)
    texts = [json.loads(l) for l in full]
    check("both decoders agree", all(r["ktext"] == r["rtext"] is not None for r in texts), f"{len(texts)} records")

    # Registers that hold an address keep it.
    rng, varied = random.Random(SEED), []
    for c in cases:
        for _ in range(VARIATIONS):
            regs = {r: v if r in ("rsp", "rsi") else hex(rng.choice([rng.getrandbits(64), rng.choice(EDGES)]))
                    for r, v in c["state"]["regs"].items()}
            varied.append(dict(c, stratum="smoke", seed=SEED, case=len(varied),
                               state=dict(c["state"], regs=regs, flags=rng.randrange(64))))
    start = time.time()
    code, lines, note = run(["--fast", "-"], varied)
    seconds = time.time() - start
    (OUT / "varied-out.jsonl").write_text("\n".join(lines) + "\n")
    check("varied cases run", code == 0 and len(lines) == 2 * len(varied), note[-1])
    print(f"      {len(varied)} cases, both profiles, in {seconds:.1f} s with --fast")
    records = [json.loads(l) for l in lines]
    table = collections.Counter((r["group"], r["profile"], r["form"], r["ktext"].split()[0], tuple(r["tags"])) for r in records
                                if r["group"] != "same")
    for (g, p, f, t, tags), n in sorted(table.items()):
        print(f"      {n:4} {g}  {p}  {f} ({t})  {' '.join(tags)}")

    again = [r for r in records if r["group"] != "same"][:200]
    check("records run again from themselves alone",
          [json.loads(l) for l in run(["--fast", "-"], [{k: r[k] for k in
              ("form", "profile", "stratum", "seed", "case", "bytes", "state")} for r in again])[1]] == again, f"{len(again)}")

    ok = {"bytes": "90", "state": {}}
    for name, line in [("not JSON", "{\n"), ("no state", {"bytes": "90"}), ("bad hex", {"bytes": "9g", "state": {}}),
                       ("odd hex", {"bytes": "909", "state": {}}), ("unknown register", {"bytes": "90", "state": {"regs": {"rxx": 1}}}),
                       ("unknown field", {"bytes": "90", "state": {"flag": 1}}), ("flags too large", {"bytes": "90", "state": {"flags": 64}}),
                       ("unknown profile", dict(ok, profile="arm")), ("page not aligned", {"bytes": "90", "state": {"mem": [{"base": "0x10"}]}})]:
        code, lines, note = run(["-"], [ok, line, ok])
        check(f"refused: {name}", code == 2 and len(lines) == 5 and "error" in json.loads(lines[2]) and json.loads(lines[2])["line"] == 2,
              json.loads(lines[2]).get("error", "") if len(lines) == 5 else "")
    code, lines, _ = run(["--bytes", "0f 05"])
    check("one instruction on the command line", code == 0 and '"syscall"' in "".join(lines))
    print(f"failures: {len(bad)}")
    sys.exit(bool(bad))


main()
