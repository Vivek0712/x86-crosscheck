#!/usr/bin/env python3
"""decode_all.py [--binary FILE] [--plant N] [--seed S]      (hypothesis H2)

Reads every instruction of the executable segments of Doppio's program with Doppio's decoder and with Rattle's, under both
vendors' dialects, and compares length, meaning and text (compare/DecodeAll.lean says how). Then plants N wrong readings,
by giving Rattle's decoder altered bytes, and counts how many are reported. Writes

    results/decode_all.jsonl.gz         one line for each address and dialect
    results/decode_planted.jsonl        the planted errors, each with its kind and what was reported
    results/decode_all_summary.json     the counts

Needs Doppio's program: --binary, or DOPPIO_BIN, or src/doppio/checker/bin/doppio (sha256 ad803a39...).
Exit status 0 if nothing differs, every byte is covered and every planted error is reported.
"""
import argparse, collections, gzip, hashlib, json, os, pathlib, random, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import x86enc as X
W = X.W
DOPPIO = pathlib.Path(os.environ.get("DOPPIO_BIN") or W / "src/doppio/checker/bin/doppio")


def plant(rng, i):
    """Altered bytes and the kind of the error, or None if this kind does not fit the instruction."""
    kind = rng.choice(["register", "width", "displacement", "immediate", "condition", "length"])
    b, at = bytearray(i.bytes), i.at
    if kind == "register":
        digit = i.op in (0x80, 0x81, 0x83, 0xC1, 0xD1, 0xD3, 0xC6, 0xC7, 0xF6, 0xF7, 0xFF, 0x0F18) or 0x0F90 <= i.op < 0x0FA0
        if "modrm" in at and not digit: b[at["modrm"]] ^= 8 << rng.randrange(3)
        elif "modrm" in at and i.mod == 3: b[at["modrm"]] ^= 1 << rng.randrange(3)
        elif "modrm" not in at and i.rm is not None and (0x50 <= i.op < 0x60 or 0xB8 <= i.op < 0xC0 or i.op >= 0x0FC8): b[at["op"]] ^= 1 << rng.randrange(3)
        else: return None
        # xchg names the same two registers in either order
        if i.op == 0x87 and set((X.parse(bytes(b)).reg, X.parse(bytes(b)).rm)) == {i.reg, i.rm}: return None
    elif kind == "width":
        if "rex" not in at or i.form[0] in ("pushq", "popq", "movabsq", "movslq") or i.width == 8: return None
        b[at["rex"]] ^= 8
    elif kind == "displacement":
        if "disp" not in at: return None
        b[at["disp"] + rng.randrange(1 if i.mod == 1 else 4)] ^= 1 << rng.randrange(8)
    elif kind == "immediate":
        if "imm" not in at: return None
        b[at["imm"] + rng.randrange(len(b) - at["imm"])] ^= 1 << rng.randrange(8)
    elif kind == "condition":
        if not (0x70 <= i.op < 0x80 or 0x0F40 <= i.op < 0x0F50 or 0x0F80 <= i.op < 0x0FA0): return None
        b[at["op"]] ^= 1 << rng.randrange(4)
    else:       # the same displacement in 4 bytes: the same meaning, 3 bytes longer
        if i.mod != 1: return None
        b[at["modrm"]] += 0x40
        k = at["disp"]
        b[k:k + 1] = i.disp.to_bytes(4, "little", signed=True)
    return kind, bytes(b)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--binary", type=pathlib.Path, default=DOPPIO)
    p.add_argument("--plant", type=int, default=200)
    p.add_argument("--seed", type=int, default=20261229)
    a = p.parse_args()
    program = subprocess.run([W / "compare/build.sh"], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    out, tmp = W / "results", W / "build/sweep"
    out.mkdir(exist_ok=True); tmp.mkdir(parents=True, exist_ok=True)
    counts, forms, stops, seen, total = collections.Counter(), collections.Counter(), [], {}, 0
    with gzip.GzipFile(out / "decode_all.jsonl.gz", "wb", mtime=0) as f:
        for base, code in X.segments(a.binary):
            (tmp / "segment.bin").write_bytes(code)
            r = subprocess.run([program, "walk", str(base), tmp / "segment.bin"], capture_output=True, text=True)
            print(r.stderr.strip())
            if r.returncode: stops.append(r.stderr.strip())
            f.write(r.stdout.encode())
            at = base
            for l in r.stdout.splitlines():
                j = json.loads(l)
                counts[j["dialect"], j["verdict"]] += 1
                if j["dialect"] == "intel":
                    if int(j["address"], 16) != at: stops.append(f"gap at {at:#x}")
                    at += j["doppio_length"]
                    total += 1
                    i = X.parse(bytes.fromhex(j["bytes"]))
                    forms[i.form if i and len(i.bytes) == j["doppio_length"] else None] += 1
                    if i: seen[i.bytes] = i
            if at != base + len(code): stops.append(f"covered to {at:#x} only")
    listed = {tuple(l.split("\t")[:2]): int(l.split("\t")[2]) for l in (W / "notes/FORMS.tsv").read_text().splitlines()[1:]}

    rng, every, planted = random.Random(a.seed), sorted(seen), []
    while len(planted) < a.plant:
        i = seen[rng.choice(every)]
        q = plant(rng, i)
        if q: planted.append((q[0], i.bytes, q[1]))
    (tmp / "planted.txt").write_text("".join(f"{x.hex()} {y.hex()}\n" for _, x, y in planted))
    rows = subprocess.run([program, "pairs", tmp / "planted.txt"], check=True, stdout=subprocess.PIPE, text=True).stdout.splitlines()
    caught, missed = collections.Counter(), set()
    with open(out / "decode_planted.jsonl", "w") as f:
        for n, l in enumerate(rows):
            j = json.loads(l)
            j["planted"] = planted[n // 2][0]
            caught[j["planted"], j["verdict"]] += 1
            if j["verdict"] == "same": missed.add(n // 2)
            f.write(json.dumps(j, sort_keys=True) + "\n")
    s = {"binary_sha256": hashlib.sha256(a.binary.read_bytes()).hexdigest(), "instructions": total, "distinct_encodings": len(seen),
         "stops": stops, "forms": len(forms), "forms_equal_to_FORMS.tsv": dict(forms) == listed,
         "verdicts": {f"{d}: {v}": n for (d, v), n in sorted(counts.items())},
         "planted": len(planted), "planted_seed": a.seed, "planted_reported": len(planted) - len(missed), "planted_by_kind": {f"{k}: {v}": n for (k, v), n in sorted(caught.items())}}
    (out / "decode_all_summary.json").write_text(json.dumps(s, indent=1) + "\n")
    print(json.dumps(s, indent=1))
    differ = sum(n for (_, v), n in counts.items() if v != "same")
    sys.exit(bool(differ or stops or missed or not s["forms_equal_to_FORMS.tsv"]))


if __name__ == "__main__":
    main()
