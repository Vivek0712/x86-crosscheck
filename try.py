#!/usr/bin/env python3
"""Ask both models about one instruction and print what each allows.

    ./try.py "0f bd c3" rax=0xffffffffffffffff rbx=0
    ./try.py "48 01 d8" rax=5 rbx=7 cf=1

Registers that are not named are 0 and flags are clear. For memory operands use
./run.sh --bytes HEX --state JSON, whose raw output this script summarises.
"""
import json, pathlib, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent
FLAGS = ["cf", "pf", "af", "zf", "sf", "of"]  # bit order of the harness: ff + 1 sets cf, pf, af and zf
WORD = {"same": "SAME: both models allow the same outcomes",
        "kraken-allows-more": "KRAKEN ALLOWS MORE: harmless for a proof that rests on Kraken",
        "rattle-allows-more": "RATTLE ALLOWS MORE: Kraken forbids an outcome that Rattle allows",
        "conflict": "CONFLICT: each model allows an outcome that the other forbids",
        "not-compared": "NOT COMPARED"}


def flags(mask):
    """A set of flag settings, given as a 64-bit mask with one bit for each of the 64 settings."""
    m = int(mask, 16)
    on = [s for s in range(64) if m >> s & 1]
    out = []
    for i, f in enumerate(FLAGS):
        seen = {s >> i & 1 for s in on}
        out.append(f"{f}={'*' if len(seen) == 2 else seen.pop()}")
    return " ".join(out)


def ask(code, state):
    r = subprocess.run([str(ROOT / "run.sh"), "--bytes", code, "--state", json.dumps(state)],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stderr or r.stdout)
    d, i, out = json.JSONDecoder(), 0, []
    while r.stdout[i:].strip():
        while r.stdout[i].isspace(): i += 1
        o, i = d.raw_decode(r.stdout, i); out.append(o)
    return out


def main(args):
    if not args or args[0] in ("-h", "--help"):
        sys.exit(__doc__)
    code, regs, state = args[0], {}, {}
    for a in args[1:]:
        k, v = a.lower().split("=")
        if k in FLAGS: state["flags"] = state.get("flags", 0) | int(v, 0) << FLAGS.index(k)
        else: regs[k] = hex(int(v, 0))
    state["regs"] = regs
    answers = ask(code, state)
    print(f"instruction   {code}   {answers[0]['rtext']}")
    print("before        " + "  ".join(f"{k}={v}" for k, v in regs.items()))
    for a in answers:
        print(f"\n{a['profile'].upper()}")
        for side in ("kraken", "rattle"):
            r = a[side]
            for n, o in enumerate(r["nexts"]):
                diff = [f"{k}={v}" for k, v in sorted(o["regs"].items()) if int(v, 16) != int(regs.get(k, "0x0"), 16)]
                print(f"  {side if n == 0 else '':8}{'allows' if n == 0 else 'or':6} {'  '.join(diff) or 'no register change':28} {flags(o['flagset'])}")
            for f in r["faults"]:
                print(f"  {side:8}allows a {f if isinstance(f, str) else json.dumps(f)} fault")
        print(f"  -> {WORD[a['group']]}")
    print("\n* = either value is allowed (each flag is shown on its own)")


if __name__ == "__main__":
    main(sys.argv[1:])
