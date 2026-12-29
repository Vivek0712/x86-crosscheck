#!/usr/bin/env python3
"""by_form.py RUN.pl OUT.csv      for each form: which one-bit errors in its outputs acted and were caught

The errors FK-* (Kraken side) and FR-* (Rattle side) flip one bit in a register, a changed byte, rip or a defined flag.
"-" means that the form never has such an output here (for example no changed byte)."""
import collections, csv, json, pathlib, sys
W = pathlib.Path(__file__).resolve().parent.parent
forms = [" ".join(l.split("\t")[:2]) for l in (W / "notes/FORMS.tsv").read_text().splitlines()[1:]]
kinds = [r["id"] for r in csv.DictReader((W / "notes/PLANTED.tsv").open(), delimiter="\t") if r["id"][:3] in ("FK-", "FR-")]
acted, caught, cases = collections.Counter(), collections.Counter(), collections.Counter()
for l in open(sys.argv[1]):
    c = json.loads(l); f = c["form"]; cases[f] += 1
    for e, h in c["hit"].items():
        if e in kinds: acted[f, e] += 1; caught[f, e] += h[:2] != c["base"][:2]
with open(sys.argv[2], "w") as o:
    w = csv.writer(o, lineterminator="\n"); w.writerow(["form", "cases", *kinds])
    for f in forms: w.writerow([f, cases[f], *(f"{caught[f, e]}/{acted[f, e]}" if acted[f, e] else "-" for e in kinds)])
ran = [f for f in forms if cases[f]]
missed = [(f, e) for f in ran for e in kinds if acted[f, e] and not caught[f, e]]
print(f"one-bit errors: {len(ran)} forms; {sum(1 for f in ran for e in kinds if acted[f, e])} pairs of form and error acted; pairs never caught: {missed}; "
      f"forms with a caught error on both sides: {sum(any(caught[f, e] for e in kinds if e[1] == 'K') and any(caught[f, e] for e in kinds if e[1] == 'R') for f in ran)}")
