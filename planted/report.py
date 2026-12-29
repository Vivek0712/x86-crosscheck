#!/usr/bin/env python3
"""report.py CASES-RUN.jsonl [--unchanged OUT.jsonl] [--tsv FILE]

Table of planted errors from the output of `planted`. An error is caught by a case if the group of that case differs from
the group in the unchanged run, and caught as expected if the new group is the one named in notes/PLANTED.tsv.
--unchanged: output of ./run.sh on the same cases. Checks that the changed copies, asleep, give the same groups.
"""
import argparse, collections, csv, json, pathlib, sys

W = pathlib.Path(__file__).resolve().parent.parent
LETTER = {"same": "s", "kraken-allows-more": "k", "rattle-allows-more": "r", "conflict": "c", "not-compared": "n"}
NAME = {v: k for k, v in LETTER.items()}


def planted():
    return list(csv.DictReader((W / "notes/PLANTED.tsv").open(), delimiter="\t"))


def main():
    p = argparse.ArgumentParser(); p.add_argument("run"); p.add_argument("--unchanged"); p.add_argument("--tsv")
    a = p.parse_args()
    acted, caught, expected = (collections.defaultdict(collections.Counter) for _ in range(3))
    groups, forms, text = collections.defaultdict(collections.Counter), collections.defaultdict(set), collections.Counter()
    total, by_form, both = 0, collections.Counter(), []
    want = {r["id"]: LETTER[r["expected"]] for r in planted()}
    for l in open(a.run):
        c = json.loads(l)
        if "error" in c:
            sys.exit(f"unreadable case: {c}")
        total += 1; by_form[c["form"]] += 1
        both.append(tuple(c["base"][:2]))
        for e, (i, m, d) in c["hit"].items():
            acted[e][c["form"]] += 1
            text[e] += d
            new = {g for g, b in ((i, c["base"][0]), (m, c["base"][1])) if g != b}
            if new:
                caught[e][c["form"]] += 1
                forms[e].add(c["form"])
                for g in new:
                    groups[e][g] += 1
                if want[e] in new:
                    expected[e][c["form"]] += 1
    if a.unchanged:
        got = collections.defaultdict(list)
        lines = [json.loads(l) for l in open(a.unchanged)]
        pairs = [(LETTER[lines[i]["group"]], LETTER[lines[i + 1]["group"]]) for i in range(0, len(lines), 2)]
        print(f"asleep, the changed copies give the groups of the unchanged program: {pairs == both} ({len(pairs)} cases)")
    rows = []
    for r in planted():
        e = r["id"]
        n, k, x = (sum(d[e].values()) for d in (acted, caught, expected))
        rows.append(dict(id=e, side=r["side"], layer=r["layer"], category=r["category"], rare=r["rare"], real=r["real_source"] != "-",
                         cases=total, acted=n, caught=k, caught_as_expected=x, acted_not_caught=n - k, text_differs=text[e],
                         forms_acted=len(acted[e]), forms_caught=len(forms[e]),
                         groups=" ".join(f"{NAME[g]}:{c}" for g, c in groups[e].most_common()),
                         forms_acted_but_never_caught=";".join(sorted(set(acted[e]) - forms[e])),
                         status="caught" if x else "caught, other direction" if k else "MISSED" if n else "NEVER ACTED"))
    out = open(a.tsv, "w") if a.tsv else sys.stdout
    w = csv.DictWriter(out, rows[0], delimiter="\t", lineterminator="\n"); w.writeheader(); w.writerows(rows)
    print(total, "cases,", len(by_form), "forms;", dict(collections.Counter(r["status"] for r in rows)))
    for r in rows:
        if r["status"] != "caught":
            print(r["id"], r["status"], r["groups"])


main()
