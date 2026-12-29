#!/usr/bin/env python3
"""cases.py IN.jsonl[.gz] OUT.bin     turns the project's cases into the simple binary form that runner.c reads.

A case is an object with `bytes` and `state`, as harness/Common.lean writes them and harness/Run.lean reads them, with
the same defaults for parts left out. All other fields are ignored here. Two cases with the same bytes and the same state
are one case: its id is a hash of both, so an observation can never be joined to a case with another state.

Also a module: `case_id(bytes, state)` is used by judge.py.
"""
import gzip, hashlib, json, struct, sys

REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]


def number(x, limit=2**64):
    n = x if type(x) is int else int(x, 16) if x.startswith("0x") else int(x)
    if not 0 <= n < limit:
        raise ValueError(f"number out of range: {x}")
    return n


def only(d, allowed):
    for k in d:
        if k not in allowed:
            raise ValueError(f"unknown field: {k}")


def normal(code, state):
    """(bytes, regs, rip, flags, df, pages) with pages sorted: (base, rights 1 r 2 w 4 x, fill, ((offset, value), ...))."""
    only(state, ("regs", "rip", "flags", "df", "mem"))
    regs = state.get("regs") or {}
    only(regs, REGS)
    df = state.get("df")
    if df not in (None, True, False):
        raise ValueError("df")
    pages = []
    for p in state.get("mem") or []:
        only(p, ("base", "perm", "fill", "over"))
        base, perm, fill, over = number(p["base"]), p.get("perm", "rw-"), number(p.get("fill") or 0, 256), {}
        if base % 4096 or len(perm) != 3 or set(perm) - set("rwx-"):
            raise ValueError("page")
        for a, v in p.get("over") or []:
            a = number(a)
            if a // 4096 != base // 4096:
                raise ValueError("an address on another page")
            over.setdefault(a % 4096, number(v, 256))           # the first entry counts, as in Mem.byte?
        pages.append((base, sum(b for c, b in (("r", 1), ("w", 2), ("x", 4)) if c in perm), fill,
                      tuple(sorted((o, v) for o, v in over.items() if v != fill))))
    rip = state.get("rip")
    return (bytes.fromhex(code.replace(" ", "")), tuple(number(regs.get(r) or 0) for r in REGS),
            0x401000 if rip is None else number(rip), number(state.get("flags") or 0, 64), bool(df), tuple(sorted(pages)))


def ident(n):
    return hashlib.sha256(repr(n).encode()).hexdigest()[:32]


def case_id(code, state):
    return ident(normal(code, state))


def pack(n, index):
    code, regs, rip, flags, df, pages = n
    refuse = 2 if not 1 <= len(code) <= 15 else 1 if len({p[0] for p in pages}) < len(pages) else 0
    out = [struct.pack("<16sQBB16s16QQBBH", bytes.fromhex(ident(n)), index, refuse, min(len(code), 255), code[:15], *regs,
                       rip, flags, df, len(pages))]
    for base, perm, fill, over in pages:
        out.append(struct.pack("<QBBH", base, perm, fill, len(over)))
        out.extend(struct.pack("<HB", *o) for o in over)
    return b"".join(out)


def lines(path):
    with (gzip.open if str(path).endswith(".gz") else open)(path, "rt") as f:
        for l in f:
            if l.strip():
                yield json.loads(l)


def main():
    source, target = sys.argv[1:]
    seen, read = set(), 0
    with open(target, "wb") as f:
        f.write(b"XCPU0001")
        for read, c in enumerate(lines(source), 1):
            try:
                n = normal(c["bytes"], c["state"])
            except (KeyError, ValueError, TypeError) as e:
                sys.exit(f"case {read}: {e!r}")
            i = ident(n)
            if i not in seen:
                seen.add(i)
                f.write(pack(n, read - 1))
    print(json.dumps({"lines": read, "different_cases": len(seen)}))


if __name__ == "__main__":
    main()
