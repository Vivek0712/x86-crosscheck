#!/usr/bin/env python3
"""Draw every figure of the README and the article from the files in results/. Standard library only.

    scripts/figures.py            SVG, light and dark, into docs/img
    scripts/figures.py --png      also PNG of the light ones, with Chrome or Chromium
"""
import csv, html, json, os, pathlib, shutil, subprocess, sys, tempfile
from collections import defaultdict

W = pathlib.Path(__file__).resolve().parent.parent
IMG = W / "docs/img"
SANS = "-apple-system,Segoe UI,Helvetica,Arial,sans-serif"
MONO = "ui-monospace,SFMono-Regular,Menlo,Consolas,monospace"
MODES = {
    "light": dict(bg="#ffffff", card="#f6f8fa", ink="#191919", soft="#5c5c5c", grid="#e4e4e4", line="#b4b4b4",
                  s1="#257de0", s2="#f47230", s3="#00b894", s7="#6a4ce2", tint="#9cc5f3", none="#d5d5d5", bad="#c62828"),
    "dark": dict(bg="#191919", card="#242424", ink="#efefef", soft="#a6a6a6", grid="#333333", line="#5e5e5e",
                 s1="#338ced", s2="#e76624", s3="#00a888", s7="#9887ef", tint="#1f4f85", none="#4a4a4a", bad="#ff6b6b"),
}
esc = html.escape


def text(x, y, s, c, size=15, weight=400, anchor="start", mono=False):
    font = f' font-family="{MONO}" xml:space="preserve"' if mono else ""
    return f'<text x="{x}" y="{y}" fill="{c}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}"{font}>{esc(str(s))}</text>'


def svg(w, h, alt, body, bg):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" font-family="{SANS}" role="img" '
            f'aria-label="{esc(alt)}"><rect width="{w}" height="{h}" fill="{bg}"/>{"".join(body)}</svg>\n')


def pairs():
    """Status of each form and vendor, from the sweep's table and the list of theorems."""
    n = defaultdict(lambda: defaultdict(int))
    for r in csv.DictReader(open(W / "results/sweep_by_stratum.csv")):
        if r["counts_for_H1"] != "yes" or r["form"].startswith("syscall"): continue
        for k in ("cases", "rattle_allows_more", "conflict", "not_compared"):
            n[r["form"], r["vendor"]][k] += int(r[k])
    proved = {f'{r["mnemonic"]} {r["operands"]}' for r in csv.DictReader(open(W / "proofs/forms/STATUS.csv"))
              if r["status"] == "proved for all states"}
    norm = lambda f: f.replace(",", " ").replace("  ", " ").strip()
    proved = {norm(p) for p in proved}
    kept = set(json.load(open(W / "results/undecided_preliminary.json")))
    out = {}
    for (f, v), c in n.items():
        if c["rattle_allows_more"] + c["conflict"]: s = "hole"
        elif norm(f) in proved: s = "proved"
        elif 100 * c["not_compared"] >= c["cases"] or f"{f} | {v}" in kept: s = "undecided"  # rule change C7
        else: s = "tested"
        out[f, v] = s
    return out


def agreement(c):
    st = pairs(); forms = sorted({f for f, _ in st})
    order = ["proved", "tested", "undecided", "hole"]
    name = {"proved": "Proved for every input, and tested", "tested": "Tested, no possible hole found",
            "undecided": "Undecided: too many memory cases did not finish", "hole": "Possible hole found"}
    col = {"proved": c["s1"], "tested": c["tint"], "undecided": c["none"], "hole": c["bad"]}
    count = {k: sum(v == k for v in st.values()) for k in order}
    b = [text(40, 48, "One square for each instruction form", c["ink"], 22, 600),
         text(40, 74, f"{len(forms)} forms, compared under Intel's and AMD's rules. Memory rights and invalid addresses are reported apart.", c["soft"], 14)]
    size, gap, cols = 24, 3, 17
    for k, v in enumerate(("intel", "amd")):
        x0 = 40 + k * 480
        b.append(text(x0, 112, {"intel": "Intel", "amd": "AMD"}[v], c["ink"], 16, 600))
        fs = sorted(forms, key=lambda f: (order.index(st[f, v]), f))
        for i, f in enumerate(fs):
            x, y, s = x0 + i % cols * (size + gap), 126 + i // cols * (size + gap), st[f, v]
            b.append(f'<g><title>{esc(f)}: {esc(name[s])}</title><rect x="{x}" y="{y}" width="{size}" height="{size}" rx="4" fill="{col[s]}"/>')
            if s == "hole": b.append(text(x + size / 2, y + 18, "!", "#ffffff" if c["bg"] == "#ffffff" else "#191919", 16, 700, "middle"))
            b.append("</g>")
    y = 126 + -(-len(forms) // cols) * (size + gap) + 30
    for i, k in enumerate(order):
        x, yy = 40 + i % 2 * 480, y + i // 2 * 30
        b += [f'<rect x="{x}" y="{yy - 13}" width="16" height="16" rx="4" fill="{col[k]}"/>',
              text(x + 26, yy, f"{name[k]}: {count[k]}" + (" (bsrl of zero)" if k == "hole" else ""), c["ink"], 14)]
    return svg(1000, y + 58, f"Map of {len(st)} form and vendor pairs: " + ", ".join(f"{count[k]} {name[k].lower()}" for k in order), b, c["bg"])


def detection(c):
    rows = [r for r in csv.DictReader(open(W / "results/bench/planted-curve.csv"))]
    series = [("in the outcome sets", "30 errors in the results", c["s3"]), ("all", "All 77 errors", c["s1"]),
              ("of these, rare inputs only", "26 that need rare inputs", c["s2"])]
    import math
    X = lambda n: 90 + math.log10(n) / math.log10(300) * 560
    Y = lambda s: 400 - (s - .4) / .6 * 280
    b = [text(40, 48, "How many planted errors the tests catch", c["ink"], 22, 600),
         text(40, 74, "Share caught, by test cases for each form. Mean of 5 seeds; the band runs from the worst seed to the best.", c["soft"], 14)]
    for g in (.4, .6, .8, 1):
        b += [f'<path d="M90 {Y(g)}H650" stroke="{c["grid"]}"/>', text(80, Y(g) + 5, f"{g:.0%}", c["soft"], 13, anchor="end")]
    for n in (1, 3, 10, 30, 100, 300): b.append(text(X(n), 424, n, c["soft"], 13, anchor="middle"))
    b.append(text(370, 450, "Cases for each instruction form (log scale)", c["soft"], 13, anchor="middle"))
    for key, label, col in series:
        p = [(int(r["cases_per_form"]), float(r["mean_share"]), float(r["least_share"]), float(r["most_share"])) for r in rows if r["errors"] == key]
        band = " ".join(f"{X(n):.1f},{Y(h):.1f}" for n, _, _, h in p) + " " + " ".join(f"{X(n):.1f},{Y(l):.1f}" for n, _, l, _ in reversed(p))
        b.append(f'<polygon points="{band}" fill="{col}" opacity=".16"/><polyline points="' + " ".join(f"{X(n):.1f},{Y(m):.1f}" for n, m, *_ in p) +
                 f'" fill="none" stroke="{col}" stroke-width="2"/>')
        b += [f'<circle cx="{X(n):.1f}" cy="{Y(m):.1f}" r="4" fill="{col}" stroke="{c["bg"]}" stroke-width="2"/>' for n, m, *_ in p]
        total = {"in the outcome sets": 30, "all": 77, "of these, rare inputs only": 26}[key]
        yy = {"in the outcome sets": 112, "all": 142, "of these, rare inputs only": 172}[key]
        b += [f'<path d="M680 {yy - 5}h22" stroke="{col}" stroke-width="3"/>', text(710, yy, label, c["ink"], 14, 600)]
        b.append(text(970, yy, f"{round(p[-1][1] * total)} of {total}", c["ink"], 14, anchor="end"))
    b.append(text(710, 206, "Right-hand numbers: caught at 300 cases.", c["soft"], 13))
    return svg(1000, 476, "Line chart: share of planted errors caught rises with the number of cases for each form", b, c["bg"])


def cloud(c):
    box = lambda x, y, w, h, t, lines, col: [f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="10" fill="{c["bg"]}" stroke="{c["line"]}" stroke-width="1.5"/>',
        f'<rect x="{x}" y="{y}" width="6" height="{h}" fill="{col}"/>', text(x + 22, y + 32, t, c["ink"], 16, 600)] + [text(x + 22, y + 56 + 21 * i, l, c["soft"], 13.5) for i, l in enumerate(lines)]
    arrow = lambda d, x, y: f'<path d="{d}" fill="none" stroke="{c["line"]}" stroke-width="2"/><path d="M{x} {y - 5}l9 5-9 5z" fill="{c["line"]}"/>'
    b = [f'<rect x="318" y="66" width="664" height="372" rx="14" fill="{c["card"]}"/>', text(340, 96, "AWS account, us-east-1", c["soft"], 14, 600),
         text(40, 40, "Each run starts on a new machine and ends by deleting it", c["ink"], 22, 600)]
    b += box(40, 190, 230, 128, "Your computer", ["cloud/launch.py", "one job script", "one source bundle"], c["ink"])
    b += box(350, 190, 210, 128, "Amazon S3", ["bundle in", "logs and results out", "presigned links only"], c["s3"])
    b += box(660, 116, 296, 136, "Amazon EC2 m7i (Intel)", ["builds both models from public source", "runs every comparison", "runs the cases on the Intel chip"], c["s1"])
    b += box(660, 278, 296, 136, "Amazon EC2 m7a (AMD)", ["builds both models from public source", "runs the cases on the AMD chip"], c["s2"])
    b += [arrow("M270 254H340", 340, 254), arrow("M560 254H610V184H650", 650, 184), arrow("M610 254V346H650", 650, 346),
          text(340, 424, "No login, no inbound ports, ends itself", c["soft"], 13.5)]
    return svg(1000, 456, "A local launcher puts one bundle in S3; new Intel and AMD EC2 machines fetch it, run, store results in S3 and terminate", b, c["bg"])


def answers(c):
    """The results on one card. Each row: number, what it counts, and the limit that belongs to it."""
    import numbers_ as N
    n = N.numbers()
    chips = "chip_total" in n
    rows = [("1 gap", "found in Kraken, and Doppio never hits it", "bsrl with a zero input; Intel documents the missing result for some older chips", "bad"),
            ("100%", "of Doppio's instructions are read the same way by both models", "62,626 of 62,626", "s1"),
            ("102 of 171", "instruction forms are proved: Kraken allows everything Rattle allows", "all without memory operands; every register value and flag, two listed exceptions", "s1")]
    if chips:
        rows.append((n["chip_neither"], "chip results fell outside both models", f"{n['chip_total']} runs on Intel and AMD; Kraken does not allow {n['chip_outside']}, all writes to read-only memory", "s3"))
    rows += [(f"{n['h1_same_pct']}%", "of model comparisons gave the same answer", f"of {n['h1_answers']}; in {n['h1_more']} Kraken allows more, {n['h1_open']} did not finish, {n['holes']} are the gap", "s1"),
             (f"{n['undecided']} of 340", "form and vendor pairs are still undecided", "some of their memory cases were too large to finish", "none")]
    b = [text(40, 50, "What the check of Doppio's CPU model found", c["ink"], 23, 600)]
    for i, (big, what, limit, col) in enumerate(rows):
        y = 78 + i * 74
        b += [f'<path d="M40 {y}H960" stroke="{c["grid"]}"/>', f'<rect x="40" y="{y + 15}" width="6" height="44" rx="3" fill="{c[col]}"/>',
              text(62, y + 48, big, c["ink"], 30, 600), text(250, y + 32, what, c["ink"], 16, 600), text(250, y + 55, limit, c["soft"], 14)]
    return svg(1000, 78 + len(rows) * 74 + 16, "; ".join(f"{r[0]} {r[1]} ({r[2]})" for r in rows), b, c["bg"])


def terminal(cmd, out):
    def draw(c):
        lines = ["$ " + cmd] + out.rstrip().split("\n")
        w, h = 1000, 74 + 23 * len(lines)
        b = [f'<rect x="10" y="10" width="{w - 20}" height="{h - 20}" rx="10" fill="#16181d"/>'] + [f'<circle cx="{34 + 20 * i}" cy="32" r="6" fill="#4a4f59"/>' for i in range(3)]
        for i, l in enumerate(lines):
            col = "#ffffff" if i == 0 else "#ff8a80" if "CONFLICT" in l or "RATTLE ALLOWS" in l else "#7ee2a8" if "SAME" in l else "#ffd479" if "KRAKEN ALLOWS" in l else "#d5d9e0"
            b.append(text(34, 70 + 23 * i, l, col, 14.5, 600 if i == 0 or "->" in l else 400, mono=True))
        return svg(w, h, "Terminal: " + cmd, b, c["bg"])
    return draw


def poster(w, h, name):
    """The cover of the article and the picture for social posts."""
    def draw(c):
        import numbers_ as N
        n = N.numbers(); k = h / 675; Y = lambda y: round(y * k, 1)
        b = ['<defs><radialGradient id="g" cx="0.92" cy="0" r="0.95"><stop offset="0" stop-color="#10406b"/><stop offset="0.55" stop-color="#0a1a2c"/><stop offset="1" stop-color="#060b14"/></radialGradient>'
             '<linearGradient id="t" x1="0" x2="1"><stop offset="0" stop-color="#ffb648"/><stop offset="1" stop-color="#ff8a1f"/></linearGradient></defs>',
             f'<rect width="{w}" height="{h}" fill="url(#g)"/>']
        b += [f'<circle cx="{x}" cy="{y}" r="1.3" fill="#ffffff" opacity=".07"/>' for x in range(20, w, 34) for y in range(16, h, 34)]
        sp = lambda x, y, t, col, size, weight=600, gap=0, anchor="start": f'<text x="{x}" y="{Y(y)}" fill="{col}" font-size="{size}" font-weight="{weight}" letter-spacing="{gap}" text-anchor="{anchor}">{esc(t)}</text>'
        b += [sp(64, 82, "A CHECK FROM DOPPIO'S NEXT-STEPS LIST", "#ffb648", 18, 700, 2),
              f'<rect x="892" y="{Y(54)}" width="244" height="38" rx="19" fill="none" stroke="#7fc4ff" stroke-width="2"/>', sp(1014, 54 + 24.5 / k, "INDEPENDENT CHECK", "#a9d7ff", 15, 700, 1.5, "middle"),
              sp(61, 176, "Kraken, AWS Doppio's CPU model,", "#ffffff", 62, 800, -2), sp(61, 252, "checked against Anthropic's Rattle", "url(#t)", 62, 800, -2)]
        tiles = [("1 gap", "in bsrl, which does", "not affect Doppio", "#ffb21f", "#e08600", "#241500"), ("100%", "of instructions read", "the same by both", "#2f8cf0", "#1c5fb5", "#ffffff"),
                 ("102", "of 171 instruction", "forms proved in Lean", "#7a5cf0", "#5236c2", "#ffffff"), (n["chip_neither"], "Intel or AMD results", "outside both models", "#17283c", "#101d2d", "#ffffff")]
        for i, (big, l1, l2, a, z, ink) in enumerate(tiles):
            x = 64 + i * 270
            b += [f'<defs><linearGradient id="t{i}" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="{a}"/><stop offset="1" stop-color="{z}"/></linearGradient></defs>',
                  f'<rect x="{x}" y="{Y(310)}" width="256" height="{Y(200)}" rx="22" fill="url(#t{i})"' + (' stroke="#3a5674" stroke-width="1.5"' if i == 3 else "") + "/>",
                  sp(x + 24, 398, big, ink, 58, 800, -1.5), sp(x + 24, 446, l1, ink, 20, 600), sp(x + 24, 474, l2, ink, 20, 600)]
        b += [sp(64, 612, "Vivek Raja", "#ffffff", 22, 700), sp(182, 612, "AWS AI Hero", "#9fb3c8", 18, 400), sp(1136, 612, "Lean proofs and real chips on Amazon EC2", "#9fb3c8", 17, 400, 0, "end")]
        return svg(w, h, "Kraken, AWS Doppio's CPU model, checked against Anthropic's Rattle: " + "; ".join(" ".join(t[:3]) for t in tiles), b, "#060b14")
    return draw


def flat(w, h):
    """Picture for social posts: the finding itself, drawn as the 64-bit register that bsrl writes."""
    tall = h > w
    def draw(c):
        ink, paper, bg = "#111111", "#ffffff", "#ff9900"
        face = "'Avenir Next Condensed','Helvetica Neue',Arial,sans-serif"
        t = lambda x, y, s, size, weight=600, col=ink, anchor="start", font=face: f'<text x="{x}" y="{y}" fill="{col}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}" font-family="{font}">{esc(s)}</text>'
        def register(x, y, cell, high, low, size):
            """Two halves of the register; a half that differs is black."""
            half, tallc = cell * 8, cell * 1.3; out = []
            for k, (digits, odd) in enumerate(((high, high != "FFFFFFFF"), (low, False))):
                x0 = x + k * (half + 8)
                out.append(f'<rect x="{x0}" y="{y}" width="{half}" height="{tallc}" fill="{ink if odd else paper}"/>')
                out += [t(x0 + cell * (q + .5), y + tallc * .69, d, size, 700, paper if odd else ink, "middle", "Menlo,Consolas,monospace") for q, d in enumerate(digits)]
            return out
        b = [f'<rect width="{w}" height="{h}" fill="{bg}"/>']
        same, cleared = ("FFFFFFFF", "FFFFFFFF"), ("00000000", "FFFFFFFF")
        if tall:
            m, cell = 64, 59
            b += [t(m, 142, "Kraken, the CPU model in AWS's", 74, 700), t(m, 222, "Doppio, checked against", 74, 700), t(m, 302, "Anthropic's Rattle", 74, 700),
                  f'<rect x="{m}" y="344" width="{w - 2 * m}" height="4" fill="{ink}"/>',
                  t(m, 410, "A register holds all Fs. What may bsrl of 0 leave in it?", 40, 600)]
            b += [t(m, 496, "Kraken allows", 40, 700)] + register(m, 516, cell, *same, 44)
            b += [t(m, 668, "Rattle allows the same, or", 40, 700)] + register(m, 688, cell, *cleared, 44)
            b += [t(m, 818, "Intel's manual documents this for some older processors.", 36, 500),
                  t(m, 938, "This is the one gap I found.", 62, 700), t(m, 1008, "Doppio never runs bsrl on 0.", 62, 700),
                  f'<rect x="{m}" y="1052" width="{w - 2 * m}" height="4" fill="{ink}"/>',
                  t(m, 1112, "62,626 of 62,626 instructions read the same by both", 36, 500), t(m, 1160, "102 of 171 instruction forms proved in Lean", 36, 500),
                  t(m, 1208, "0 Intel or AMD chip results outside both models", 36, 500),
                  t(m, 1290, "Vivek Raja, AWS AI Hero", 34, 700), t(w - m, 1290, "Independent check", 34, 500, ink, "end")]
        else:
            m, r, cell = 80, 830, 42
            b += [t(m, 144, "Kraken, the CPU model", 70, 700), t(m, 222, "in AWS's Doppio,", 70, 700), t(m, 300, "checked against", 70, 700), t(m, 378, "Anthropic's Rattle", 70, 700),
                  t(m, 660, "This is the one gap I found.", 46, 700), t(m, 716, "Doppio never runs bsrl on 0.", 46, 700),
                  f'<rect x="{r - 45}" y="90" width="4" height="640" fill="{ink}"/>',
                  t(r, 128, "A register holds all Fs.", 42, 600), t(r, 178, "What may bsrl of 0 leave in it?", 42, 600),
                  t(r, 276, "Kraken allows", 38, 700), *register(r, 296, cell, *same, 32),
                  t(r, 432, "Rattle allows the same, or", 38, 700), *register(r, 452, cell, *cleared, 32),
                  t(r, 558, "Intel's manual documents this for some older processors.", 32, 500),
                  t(r, 640, "62,626 of 62,626 instructions read the same by both", 32, 500), t(r, 682, "102 of 171 instruction forms proved in Lean", 32, 500),
                  t(r, 724, "0 Intel or AMD chip results outside both models", 32, 500),
                  t(m, 822, "Vivek Raja, AWS AI Hero", 34, 700), t(w - m, 822, "Independent check", 34, 500, ink, "end")]
        return svg(w, h, "Kraken, the CPU model in AWS's Doppio, checked against Anthropic's Rattle. For bsrl with input 0 Kraken allows an unchanged register; Rattle also allows a cleared upper half. Doppio never runs bsrl on 0.", b, bg)
    return draw


def chrome():
    for p in (os.environ.get("CHROME"), "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome", shutil.which("google-chrome"), shutil.which("chromium")):
        if p and pathlib.Path(p).exists(): return p
    sys.exit("PNG needs Chrome or Chromium; set CHROME")


def png(src, dst, scale=None):
    s = src.read_text(); w, h = (int(float(s.split(k + '="')[1].split('"')[0])) for k in (" width", " height"))
    with tempfile.TemporaryDirectory() as t:
        page = pathlib.Path(t) / "p.html"; page.write_text(f'<body style="margin:0">{s}</body>')
        subprocess.run([chrome(), "--headless=new", "--disable-gpu", "--hide-scrollbars", f"--user-data-dir={t}/c", f"--screenshot={dst}",
                        f"--window-size={w},{h}", f"--force-device-scale-factor={scale or (1 if 'cover' in src.name or 'portrait' in src.name or src.name.startswith('x-') else 2)}", page.as_uri()], check=True, capture_output=True, timeout=90)


if __name__ == "__main__":
    out = W / "docs/terminal-bsrl.txt"
    cmd, body = out.read_text().split("\n", 1)
    figs = {"answers": answers, "agreement": agreement, "detection": detection, "cloud": cloud, "terminal-bsrl": terminal(cmd[2:], body), "cover": poster(1200, 675, "cover"), "portrait": flat(1080, 1350), "x": flat(1600, 900)}
    for name, f in figs.items():
        for m, c in MODES.items():
            if name in ("cover", "portrait", "x", "terminal-bsrl") and m == "dark": continue
            (IMG / f"{name}-{m}.svg").write_text(f(c))
    print(len(figs), "figures;", {s: list(pairs().values()).count(s) for s in ("proved", "tested", "undecided", "hole")})
    if "--png" in sys.argv:
        (W / "docs/article/img").mkdir(parents=True, exist_ok=True)
        for name in [*figs, "overview"]: png(IMG / f"{name}-light.svg", W / f"docs/article/img/{name}.png")
        png(IMG / "x-light.svg", W / "docs/article/img/cover-flat.png", .75)
