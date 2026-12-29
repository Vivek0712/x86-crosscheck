#!/usr/bin/env python3
"""minimise.py        makes every distinct difference small

Reads results/sweep_differences.jsonl and shrinks the state of each example as long as the difference stays of the same
kind (group, reason and tags, see sweep_table.py): registers, flags and memory bytes to zero, pages left out, `rip` to
0x401000. Then one example is kept for each cause: the kind without the instruction. Writes

    results/differences_minimal.jsonl     every distinct difference, shrunk; `count` is the number of records it stands for
    results/differences_by_cause.json     one smallest example for each cause, with the instructions that show it

Every line of the first file can be given to run.sh as it is, after `jq -c '{bytes,profile,stratum,seed,case,state}'`.
"""
import collections, copy, json, pathlib, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from sweep_table import W, reason
FIELDS = ("form", "profile", "stratum", "seed", "case", "bytes", "state")


def run(cases):
    text = "".join(json.dumps({k: c[k] for k in FIELDS}) + "\n" for c in cases)
    out = subprocess.run([W / "run.sh", "--fast", "-"], input=text, check=True, capture_output=True, text=True).stdout
    return [json.loads(l) for l in out.splitlines()]


def kind(j):
    # a scan (bsr) keeps a source that is zero, or not zero: those are two strata. Bits 8 to 15 of each 16 have ZF set.
    zero = j["ktext"].startswith("bsr") and "nexts" in j.get("kraken", {}) and [int(n["flagset"], 16) & 0x00FF00FF00FF00FF == 0 for n in j["kraken"]["nexts"]]
    return j["group"], reason(j) if j["group"] != "same" else "", tuple(t for t in j["tags"] if t != "shape-fixed"), zero


def smaller(state):
    """States a little simpler than this one, the boldest first."""
    zero = [r for r, v in state["regs"].items() if v != "0x0"]
    edits = [("regs", r) for r in zero] + [("flags",)] * (state["flags"] != 0) + [("rip",)] * (state["rip"] != "0x401000")
    for k, p in enumerate(state["mem"]):
        if p["over"]: edits.append(("over", k))
        if p["fill"]: edits.append(("fill", k))
    def apply(es):
        s = copy.deepcopy(state)
        for e in es:
            if e[0] == "regs": s["regs"][e[1]] = "0x0"
            elif e[0] == "flags": s["flags"] = 0
            elif e[0] == "rip": s["rip"] = "0x401000"
            elif e[0] == "over": s["mem"][e[1]]["over"] = []
            else: s["mem"][e[1]]["fill"] = 0
        return s
    size = len(edits)
    while size >= 1:
        for k in range(0, len(edits), size): yield apply(edits[k:k + size])
        size //= 2
    for k in range(len(state["mem"])):
        s = copy.deepcopy(state); del s["mem"][k]; yield s


def main():
    records = [json.loads(l) for l in open(W / "results/sweep_differences.jsonl")]
    # a budget overrun has no small example: which paths are left out is a matter of cost
    work = [r for r in records if r["group"] != "not-compared"]
    want, open_ = [kind(r) for r in work], set(range(len(work)))
    rounds = 0
    while open_:
        rounds += 1
        batch, owner = [], []
        for n in sorted(open_):
            for s in smaller(work[n]["state"]): batch.append(dict(work[n], state=s)); owner.append(n)
        better = {}
        for n, c, j in zip(owner, batch, run(batch)):
            if n not in better and kind(j) == want[n]: better[n] = dict(j, difference=work[n]["difference"], count=work[n]["count"], run=work[n]["run"])
        for n, j in better.items(): work[n] = j
        open_ = set(better)
    causes = collections.defaultdict(list)
    with open(W / "results/differences_minimal.jsonl", "w") as f:
        for j in work:
            f.write(json.dumps(j, sort_keys=True) + "\n")
            d = j["difference"]
            causes[d["group"], d["stratum"], d["reason"], d["tags"]].append(j)
    out = []
    for (g, s, why, tags), js in sorted(causes.items()):
        weight = lambda j: (len(j["bytes"]), sum(v != "0x0" for v in j["state"]["regs"].values()), j["bytes"])
        best = min(js, key=weight)
        out.append({"group": g, "stratum": s, "reason": why, "tags": tags, "records": sum(j["count"] for j in js),
                    "records_by_vendor": {p: sum(j["count"] for j in js if j["profile"] == p) for p in ("intel", "amd")},
                    "instructions": sorted({j["difference"]["instruction"] for j in js}), "example": best})
    (W / "results/differences_by_cause.json").write_text(json.dumps(out, indent=1) + "\n")
    print(f"{len(work)} differences shrunk in {rounds} rounds, {len(out)} causes; {len(records) - len(work)} not-compared kinds left as they are")
    for c in out: print(c["records"], c["group"], c["stratum"], c["reason"], c["tags"], c["records_by_vendor"], c["example"]["ktext"], sep=" | ")


if __name__ == "__main__":
    main()
