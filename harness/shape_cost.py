"""How many paths the stratum `shape` has: which memory forms finish within the budget when no shape choice is fixed.

Prints one line for each form, address and limit. Not a run for any hypothesis.
"""
import json, pathlib, subprocess, sys, time
W = pathlib.Path(__file__).resolve().parent.parent
FORMS = [("0fb706", "load 2"), ("668906", "store 2"), ("8b06", "load 4"), ("8906", "store 4"), ("0106", "add 4 to memory"),
         ("488b06", "load 8"), ("488906", "store 8"), ("480106", "add 8 to memory")]
PLACES = [(0x20100, "aligned"), (0x20101, "in a line"), (0x2003F, "across lines"), (0x20FFF, "across pages")]
limits = [int(x) for x in sys.argv[1:]] or [20000]
for code, name in FORMS:
    for address, place in PLACES:
        for limit in limits:
            case = {"bytes": code, "state": {"regs": {"rsi": hex(address), "rax": "0x0102030405060708"},
                    "mem": [{"base": "0x20000", "fill": 3}, {"base": "0x21000", "fill": 5}]}}
            start = time.time()
            out = subprocess.run([W / "run.sh", "--shapes", "--full", "--fast", "--limit", str(limit), "-"], check=True,
                                 input=json.dumps(case) + "\n", capture_output=True, text=True).stdout.splitlines()
            r = [json.loads(l) for l in out]
            print(f"{name:16} {place:13} limit {limit:8}", *(f"{x['profile']}: {x['group']}, complete={x['rattle']['complete']}, "
                  f"end states {len(x['rattle']['nexts'])};" for x in r), f"{time.time() - start:.1f} s", flush=True)
