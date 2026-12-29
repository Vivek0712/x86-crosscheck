#!/usr/bin/env python3
"""judge.py --cpu cpu.json --obs OBS.jsonl[.gz]... --records REC.jsonl[.gz]... --forms FORMS.tsv --out DIR [--plant K]

Asks for every case whether what the processor did is a member of Kraken's set and of Rattle's set.

OBS are the lines of runner.c. REC are the lines of run.sh --full on the same cases (without --full the records of the
group `same` hold no sets, and such cases are "not-judged"). The two are joined by a hash of the bytes and the state.
Rattle has one set for each vendor. Only the records of the vendor of this processor are used.

Verdicts    both, only-kraken, only-rattle, neither     where the outcome is a member
            not-run       the runner could not run the case, with its reason
            not-judged    a model gave no set, or an incomplete set that does not hold the outcome, or a side is missing
Membership is RULES.md, section 7: registers, rip, DF, changed bytes and frame are equal, and the bit of the six observed
flags is set in the mask that goes with them. So a flag that a model leaves undefined may have any value, and one that it
defines may not. A fault is a member if the set holds a fault of the same kind.
`kraken-refuses` marks sets of Kraken with a fault in them. Such a set claims nothing about the processor (section 4), so
an outcome outside it is no counterexample to Doppio's use of Kraken. It is counted apart.

Writes to DIR: verdicts.jsonl.gz (one line for each outcome), findings.jsonl (every outcome outside a set, with record and
observation), by-form.csv, by-stratum.csv, by-group.csv, reasons.csv, planted.csv, summary.json.
Status 0: done. 1: a planted error was missed, or the inputs were refused. 2: no record for this vendor. Findings do not change the status.
"""
import argparse, collections, csv, gzip, json, pathlib, sys

from cases import REGS, case_id, lines, number

VERDICTS = ["both", "only-kraken", "only-rattle", "neither", "not-run", "not-judged"]


def core(o):
    """All but the flags, in one normal form for observations and for model outcomes."""
    return (tuple(number(o["regs"][r]) for r in REGS), number(o["rip"]), o["df"], o["frame"],
            tuple(sorted((number(a), v) for a, v in o["changed"])))


def member(obs, side):
    """(True, False or None for unknown, reason)."""
    if side is None:
        return None, "the record holds no sets (run the models with --full)"
    if "skip" in side:
        return None, "skip:" + side["skip"]
    if obs["status"] == "fault":
        found = obs["fault"] in side["faults"]
    else:
        c = core(obs)
        found = any(number(n["flagset"]) >> obs["flags"] & 1 and core(n) == c for n in side["nexts"])
    if found:
        return True, ""
    if not side["complete"]:
        return None, "incomplete set"
    if not side["faults"] and not any(number(n["flagset"]) for n in side["nexts"]):
        return None, "empty set"
    return False, ""


def judge(obs, rec):
    """The verdict on one observation, for one record of the right vendor or None."""
    out = {"verdict": "", "kraken": None, "rattle": None, "tags": [], "why": ""}
    if obs is None:
        return dict(out, verdict="not-judged", why="no observation")
    if obs["status"] == "not-run":
        return dict(out, verdict="not-run", why=obs["reason"])
    if obs["status"] not in ("ok", "fault"):
        return dict(out, verdict="not-judged", why="unknown status")
    if rec is None:
        return dict(out, verdict="not-judged", why="no record")
    k, kw = member(obs, rec.get("kraken"))
    r, rw = member(obs, rec.get("rattle"))
    tags = []
    if rec.get("kraken") and rec["kraken"].get("faults"):
        tags.append("kraken-refuses")
    if obs.get("run", 0) > 0:
        tags.append("other-outcome-on-repeat")
    if obs["status"] == "fault" and "state" in rec and (obs["changed"] or any(
            number(obs["regs"][x]) != number((rec["state"].get("regs") or {}).get(x) or 0) for x in REGS)):
        tags.append("state-moved-at-fault")
    if k is None or r is None:
        verdict = "not-judged"
    else:
        verdict = {(1, 1): "both", (1, 0): "only-kraken", (0, 1): "only-rattle", (0, 0): "neither"}[k, r]
    return {"verdict": verdict, "kraken": k, "rattle": r, "tags": tags,
            "why": "; ".join(x for x in ("kraken " + kw if kw else "", "rattle " + rw if rw else "") if x)}


def plants(obs, rec):
    """Errors to plant in an observation that is in both sets: (name, new observation or None where none can be made)."""
    def new(**k):
        return dict(obs, **k)
    if obs["status"] == "fault":
        yield "fault of another kind", new(fault="other:planted")
        yield "fault taken for a normal end", None if rec["kraken"]["nexts"] or rec["rattle"]["nexts"] else new(status="ok")
        return
    regs = {r: number(obs["regs"][r]) for r in REGS}
    cores = {s: [n for n in rec[s]["nexts"]] for s in ("kraken", "rattle")}

    def outside(o):                                      # the change must not lead to another allowed outcome
        return o if all(core(o) != core(n) for s in cores.values() for n in s) else None
    for name, r in (("one bit of rax", "rax"), ("one bit of rsp", "rsp")):
        yield name, outside(new(regs=dict(obs["regs"], **{r: hex(regs[r] ^ 1 << 40)})))
    yield "rip one too far", outside(new(rip=hex(number(obs["rip"]) + 1 & 2**64 - 1)))
    yield "DF flipped", outside(new(df=not obs["df"]))
    yield "a stray byte", outside(new(changed=obs["changed"] + [["0xdead0000", 1]]))
    yield "a write lost", outside(new(changed=obs["changed"][1:])) if obs["changed"] else None
    yield "frame changed", outside(new(frame=False))
    yield "fault instead of the end", new(status="fault", fault="other:planted")
    c = core(obs)
    free = [n for s in cores.values() for n in s if core(n) == c]
    bad = [b for b in range(6) if not any(number(n["flagset"]) >> (obs["flags"] ^ 1 << b) & 1 for n in free)]
    yield "a defined flag flipped", new(flags=obs["flags"] ^ 1 << bad[0]) if bad else None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cpu", required=True)
    ap.add_argument("--obs", nargs="+", required=True)
    ap.add_argument("--records", nargs="+", required=True)
    ap.add_argument("--forms", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--plant", type=int, default=3, help="observations of each form that get planted errors")
    ap.add_argument("--smoke", action="store_true", help="accept an emulator or the signal engine; the output says so")
    a = ap.parse_args()
    cpu = json.load(open(a.cpu))
    vendor, text = cpu["vendor"], (cpu["brand"] + cpu["hypervisor_name"]).lower()
    unreal = cpu["engine"] != "ptrace" or any(x in text for x in ("virtualapple", "tcg", "qemu", "bochs"))
    if unreal and not a.smoke:
        sys.exit(f"not a real processor or not the ptrace engine: {cpu}")
    if vendor not in ("intel", "amd"):
        sys.exit(f"Rattle has no set for this vendor: {vendor}")
    processor = f"{cpu['brand'].strip()} ({cpu['family']}-{cpu['model']}-{cpu['stepping']})" + (" EMULATED" if unreal else "")
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)

    seen = {}
    for path in a.obs:
        for o in lines(path):
            l = seen.setdefault(o["id"], [])
            if any(x["run"] == o["run"] for x in l):
                sys.exit(f"{path}: case {o['id']} observed twice")
            l.append(o)

    forms = [f"{m} {o}" for m, o in (l.split("\t")[:2] for l in open(a.forms).read().splitlines()[1:])]
    by = {k: collections.defaultdict(collections.Counter) for k in ("form", "stratum", "group")}
    reasons, planted, tried = collections.Counter(), collections.Counter(), collections.Counter()
    missed, used, cases = [], set(), 0
    verdicts = gzip.open(out / "verdicts.jsonl.gz", "wt")
    findings = open(out / "findings.jsonl", "w")

    def add(o, rec, key):
        v = judge(o, rec)
        form = o["form"] if o else "?"
        rec_ = rec or {}
        for k, name in (("form", form), ("stratum", rec_.get("stratum") or "-"), ("group", rec_.get("group") or "-")):
            n = by[k][name]
            n["outcomes"] += 1
            n[v["verdict"]] += 1
            if v["kraken"] is False:
                n["outside-kraken-but-it-refuses" if "kraken-refuses" in v["tags"] else "outside-kraken"] += 1
            n["other-outcome-on-repeat"] += "other-outcome-on-repeat" in v["tags"]
        if v["why"]:
            reasons[v["verdict"], form, v["why"]] += 1
        row = dict({k: rec_.get(k) for k in ("stratum", "seed", "case", "group", "bytes")}, id=key, form=form, **v)
        if (o and o["status"] != "not-run") or v["verdict"] == "not-judged":
            row["seen"] = o
        verdicts.write(json.dumps(row) + "\n")
        if v["kraken"] is False or v["rattle"] is False:
            findings.write(json.dumps({"processor": processor, "verdict": v, "observation": o, "record": rec}) + "\n")
        if v["verdict"] == "both" and tried[form] < a.plant and rec["kraken"]["complete"] and rec["rattle"]["complete"]:
            tried[form] += 1
            for name, bad in plants(o, rec):
                if bad is None:
                    planted[form, name, "not applicable"] += 1
                    continue
                caught = judge(bad, rec)["verdict"] == "neither"
                planted[form, name, "caught" if caught else "MISSED"] += 1
                if not caught:
                    missed.append([form, name, key])

    for path in a.records:
        for rec in lines(path):
            if rec.get("profile") != vendor:
                if "error" in rec:
                    sys.exit(f"{path}: the models could not read a case: {rec}")
                continue
            if "state" not in rec:
                sys.exit(f"{path}: a record without its state. Run the models with --full.")
            key = case_id(rec["bytes"], rec["state"])
            used.add(key)
            cases += 1
            for o in seen.get(key) or [None]:
                add(o, rec, key)
    for key, l in seen.items():
        if key not in used:
            for o in l:
                add(o, None, key)
    verdicts.close()
    findings.close()

    columns = VERDICTS + ["outside-kraken", "outside-kraken-but-it-refuses", "other-outcome-on-repeat"]
    for k in by:
        with open(out / f"by-{k}.csv", "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["processor", "vendor", k, "outcomes", *columns])
            names = forms + sorted(set(by[k]) - set(forms)) if k == "form" else sorted(by[k])
            for n in names:                              # forms without a case are listed with zeros
                w.writerow([processor, vendor, n, by[k][n]["outcomes"], *(by[k][n][c] for c in columns)])
    with open(out / "reasons.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["processor", "verdict", "form", "reason", "outcomes"])
        w.writerows([processor, *k, n] for k, n in sorted(reasons.items()))
    with open(out / "planted.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["form", "planted error", "result", "times"])
        w.writerows([*k, n] for k, n in sorted(planted.items()))
    total = collections.Counter()
    for n in by["form"].values():
        total.update(n)
    judged = {f for f in forms if sum(by["form"][f][v] for v in VERDICTS[:4])}
    result = {"processor": processor, "cpu": cpu, "emulated": unreal, "records_of_this_vendor": cases, "outcomes": total["outcomes"],
              **{c: total[c] for c in columns}, "forms_judged": len(judged), "forms_never_judged": [f for f in forms if f not in judged],
              "planted_caught": sum(n for k, n in planted.items() if k[2] == "caught"), "planted_missed": len(missed),
              "planted_not_applicable": sum(n for k, n in planted.items() if k[2] == "not applicable")}
    (out / "summary.json").write_text(json.dumps(result, indent=1) + "\n")
    print(json.dumps(result, indent=1))
    if missed:
        print("MISSED planted errors:", missed[:20])
        return 1
    return 0 if cases else 2


if __name__ == "__main__":
    sys.exit(main())
