#!/usr/bin/env python3
"""Every number that the README and the article quote, read from results/. Prints JSON."""
import csv, json, pathlib, sys
W = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(W / "scripts"))
import figures

def numbers():
    s = json.load(open(W / "results/sweep_summary.json")); h = s["counting_for_H1_without_syscall"]
    st = list(figures.pairs().values()); f = lambda n: f"{n:,}"
    out = {"sweep_answers": f(s["all"]["cases"]), "sweep_cases": f(s["all"]["cases"] // 2), "h1_answers": f(h["cases"]), "h1_same": f(h["same"]),
           "h1_same_pct": f"{100 * h['same'] / h['cases']:.1f}", "holes": f(h["conflict"] + h["rattle-allows-more"]), "h1_more": f(h["kraken-allows-more"]), "h1_open": f(h["not-compared"]), "random_main": f(s["random_main"]["cases"]),
           "hole_pairs": st.count("hole"), "undecided": st.count("undecided"), "clear": st.count("proved") + st.count("tested"), "proved_pairs": st.count("proved"),
           "tested_pairs": st.count("tested"), "hole_names": sorted(s["H1_possible_holes"])}
    d = json.load(open(W / "results/decode_all_summary.json"))
    p = list(csv.DictReader(open(W / "results/planted/summary.csv")))
    out["planted"] = len(p); out["planted_any"] = sum(r["caught_as_expected_in_any"] == "yes" for r in p)
    for v in ("intel", "amd"):
        q = W / f"results/processor/{v}/summary.json"
        if q.exists():
            r = json.load(open(q)); ran = r["outcomes"] - r["not-run"]
            out |= {f"{v}_ran": f(ran), f"{v}_both": f(r["both"]), f"{v}_only_rattle": f(r["only-rattle"]), f"{v}_only_kraken": f(r["only-kraken"]),
                    f"{v}_neither": f(r["neither"]), f"{v}_forms": r["forms_judged"], f"{v}_planted": f(r["planted_caught"])}
            out["chip_total"] = f(int(out["chip_total"].replace(",", "")) + ran) if "chip_total" in out else f(ran)
    if 'chip_total' in out: out['chip_neither'] = f(sum(int(out[f'{v}_neither'].replace(',', '')) for v in ('intel', 'amd') if f'{v}_ran' in out))
    if 'chip_total' in out: out['chip_outside'] = f(sum(int(out[f'{v}_only_rattle'].replace(',', '')) for v in ('intel', 'amd') if f'{v}_ran' in out))
    return out

if __name__ == "__main__": print(json.dumps(numbers(), indent=1))
