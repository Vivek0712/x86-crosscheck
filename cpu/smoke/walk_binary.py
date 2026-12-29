#!/usr/bin/env python3
"""walk_binary.py BINARY FORMS.tsv RUNNER...     checks the runner's decoder on a whole program; runs none of it.

Walks the executable segments with the lengths that `RUNNER --forms FORMS.tsv --decode` gives, and compares the number
of instructions of each form with the column `uses` of FORMS.tsv. Status 0 if all are equal and no byte is left over.
RUNNER may be several words. FORMS.tsv must be readable under the same path for the runner, or set FORMS_IN_RUNNER.
"""
import collections, os, struct, subprocess, sys

binary, forms, *runner = sys.argv[1:]
b = open(binary, "rb").read()
start, n = struct.unpack_from("<Q", b, 32)[0], struct.unpack_from("<H", b, 56)[0]
seen, left = collections.Counter(), 0
for i in range(n):
    kind, flags, off, _, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", b, start + 56 * i)
    if kind != 1 or not flags & 1:
        continue
    code = b[off:off + size]
    text = "".join(code[j:j + 15].hex() + "\n" for j in range(size))
    out = subprocess.run([*runner, "--forms", os.environ.get("FORMS_IN_RUNNER", forms), "--decode"], input=text, capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(out) == size
    j = 0
    while j < size:
        form, length, _ = out[j].split("\t")
        if code[j:j + 2] == b"\x0f\x05":
            form, length = "syscall -", 2
        elif form == "-":
            left, length = left + 1, 1
        seen[form] += 1
        j += int(length)
want = {f"{m} {o}": int(u) for m, o, u in (l.split("\t")[:3] for l in open(forms).read().splitlines()[1:])}
wrong = {k: (seen[k], want.get(k, 0)) for k in {*seen, *want} if seen[k] != want.get(k, 0)}
print(f"instructions {sum(seen.values())}, forms {len(want)}, bytes not decoded {left}, counts that differ {wrong}")
sys.exit(bool(wrong or left))
