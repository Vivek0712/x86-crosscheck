#!/usr/bin/env python3
"""gen_sweep.py [options] > cases.jsonl        the broad comparison: cases for every form of notes/FORMS.tsv

One JSON object on a line, as harness/Run.lean and cpu/cases.py read them. Every case has its own random generator, seeded
by the text "SEED/form/stratum/number", so a case does not depend on the other options and can be made again alone.

  --seed N          (20261229)  Seed 0 is reserved: it marks the hand-picked grid of edge values, which never counts in n.
  --main N          (1000)      random cases for each form in the stratum `main`
  --grid N          (256)       cases of the grid for each form
  --other N         (200)       cases for each form in each other stratum that applies
  --h5 N            (1000)      the same for the rows of H5: `rip` for cmpq, leaq, movq m64,r64; each cause of `divide`; `bsr-zero`
  --shape N         (200)       aligned accesses in `shape`; a tenth as many each inside a line, across lines, across pages
  --part I/N                    only the cases whose number is I modulo N
  --strata a,b  --forms "addq imm,r64;retq -"  --case N       a selection
  --binary FILE                 Doppio's program (or DOPPIO_BIN, or src/doppio/checker/bin/doppio). Half of the encodings
                                are taken from it, at random; the others are made here from the rows of the opcode map
  --each-encoding N             instead of all this: every different encoding in the program, from N random states

Strata are those of RULES.md, section 6. An encoding made here uses all registers, ah to bh, every address form, both
lengths of displacements, immediates and jumps, every row of the opcode map that gives the form and that Doppio's decoder
has, and now and then a REX prefix or REX bit without effect.
"""
import argparse, json, os, pathlib, random, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import x86enc as X
from x86enc import M64, REGS

TOP, LOW = 2**47, 0x10000
LAST = TOP - 4096                       # RULES.md: addresses lie from LOW to LAST
EDGES = [0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
         0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE]         # Doppio's, processor_test.py
EDGES = sorted({(e + d) & M64 for e in EDGES for d in (-1, 0, 1)})
COUNTS = [0, 1, 2, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255]
H5_RIP = {"cmpq m64,r64", "leaq m64,r64", "movq m64,r64"}


class Again(Exception):
    """This draw does not fit the stratum."""


class Rng(random.Random):
    def below(self, n): return self.getrandbits(n.bit_length() + 16) % n
    def pick(self, l): return l[self.below(len(l))]
    def chance(self, percent): return self.below(100) < percent

    grid = None                         # the numbers of the grid that are left for this case

    def value(self, bits=64):
        if self.grid: return self.grid.pop(0) & (1 << bits) - 1
        k = self.below(100)
        if k < 30: v = self.pick(EDGES)
        elif k < 45: v = self.getrandbits(self.pick([4, 8, 16, 32]))
        else: v = self.getrandbits(64)
        return v & (1 << bits) - 1


# ---------- encodings ----------

def immediate(rng, size):
    return rng.value(8 * size).to_bytes(size, "little")


def memory(rng, rip):
    """mod, r/m, SIB byte or None, displacement, REX.X, REX.B of a random memory operand."""
    if rip: return 0, 5, None, displacement(rng, 4), rng.chance(5), rng.chance(5)
    kind = rng.pick(["base"] * 4 + ["index"] * 4 + ["index only", "number"])
    base, index, scale = rng.below(16), rng.pick([i for i in range(16) if i != 4]), rng.below(4)
    if kind in ("index only", "number"):
        ix = index if kind == "index only" else 4
        d = displacement(rng, 4) if ix != 4 else (LOW + rng.below(2**31 - 2 * LOW)).to_bytes(4, "little")
        return 0, 4, scale << 6 | (ix & 7) << 3 | 5, d, ix > 7, rng.chance(20)
    mod = rng.pick([0, 1, 2])
    if mod == 0 and base & 7 == 5: mod = 1
    d = displacement(rng, [0, 1, 4][mod])
    if kind == "index": return mod, 4, scale << 6 | (index & 7) << 3 | base & 7, d, index > 7, base > 7
    if base & 7 == 4 or rng.chance(10): return mod, 4, scale << 6 | 4 << 3 | base & 7, d, 0, base > 7
    return mod, base & 7, None, d, rng.chance(5), base > 7


def displacement(rng, size):
    if size and rng.chance(20): return rng.pick([0, 1, 2**(8 * size - 1) - 1, 2**(8 * size - 1), 2**(8 * size) - 1]).to_bytes(size, "little")
    return rng.getrandbits(8 * size).to_bytes(size, "little") if size else b""


def made(rng, form, rip=False):
    """A random encoding of the form."""
    mn, kinds = form
    op, digit, isize, rm = rng.pick(X.rows(mn, kinds))
    bits = X.width(mn)
    w = bits == 64 and mn not in X.NO_REXW
    if mn in X.NO_REXW or mn == "retq" or mn.startswith("set") or mn == "prefetcht0": w = rng.chance(5)
    r = x = b = 0
    tail = b""
    if rm in ("+r", "a"):
        n = rng.below(16) if rm == "+r" else 0
        op += n & 7 if rm == "+r" else 0
        b = n > 7 if rm == "+r" else rng.chance(5)
        r, x = rng.chance(3), rng.chance(3)
    elif rm:
        g = rng.below(16) if digit is None else (rng.below(8) if digit == "any" else digit) + 8 * rng.chance(5)
        r = g > 7
        if rm == "r":
            n = rng.below(16)
            b, x, tail = n > 7, rng.chance(5), bytes([0xC0 | (g & 7) << 3 | n & 7])
        else:
            mod, low, sib, disp, x, b = memory(rng, rip)
            tail = bytes([mod << 6 | (g & 7) << 3 | low]) + (b"" if sib is None else bytes([sib])) + disp
    rex = 0x40 | w << 3 | bool(r) << 2 | bool(x) << 1 | bool(b)
    head = (b"\x66" if bits == 16 else b"") + (bytes([rex]) if rex != 0x40 or rng.chance(25 if bits == 8 or mn == "movzbl" else 4) else b"")
    code = head + (bytes([0x0F, op & 255]) if op > 255 else bytes([op])) + tail + immediate(rng, isize)
    i = X.parse(code)
    if i is None or i.form != form or i.bytes != code:
        raise AssertionError(f"{form}: {code.hex()} reads as {i and i.form}")
    return i


# ---------- what a form does ----------

class Form:
    def __init__(self, form):
        self.form = form
        self.mn, self.kinds = form
        self.name = " ".join(form)
        ks = self.kinds.split(",")
        m = [k for k in ks if k[0] == "m"]
        self.size = int(m[0][1:]) // 8 if m else 0              # bytes of the memory operand
        self.touches = bool(m) and self.mn[:3] not in ("lea", "pre")
        self.writes = bool(m) and ks[-1][0] == "m" and self.mn[:4] not in ("push", "test", "pref", "mulq", "divq") and self.mn[:3] != "cmp"
        self.stack = {"pushq": -8, "callq": -8, "popq": 0, "retq": 0}.get(self.mn)
        self.jump = self.kinds == "label" or self.mn == "retq"
        self.div, self.bsr = self.mn.startswith("div"), self.mn.startswith("bsr")

    def strata(self, a):
        """(stratum, count)"""
        yield "main", a.main
        if self.div: yield "divide", 2 * a.h5
        if self.bsr: yield "bsr-zero", a.h5
        if self.size: yield "rip", a.h5 if self.name in H5_RIP else a.other
        if self.size or self.stack is not None: yield "unmapped", a.other
        if self.touches or self.stack is not None: yield "shape", a.shape + 3 * (a.shape // 10)
        if self.writes or self.stack == -8: yield "rights", a.other
        if self.size or self.stack is not None or self.jump: yield "noncanonical", a.other


# ---------- states ----------

def place(rng, size, how=None):
    """A random address for `size` bytes. how: aligned, line (unaligned inside a line), lines, pages."""
    how = how or rng.pick(["aligned"] * 5 + ["line"] * 3 + ["lines", "pages"])
    page = (LOW >> 12) + rng.below({0: 2**19, 1: 2**31}.get(rng.below(4), (LAST >> 12) - (LOW >> 12) - 2))
    if size == 1 or how == "aligned": at = rng.below(4096 // size) * size
    elif how == "line": at = rng.below(64) * 64 + rng.pick([o for o in range(65 - size) if o % size])
    elif how == "lines": at = rng.below(63) * 64 + 65 - size + rng.below(size - 1)
    else: at = 4097 - size + rng.below(size - 1)
    return (page << 12) + at


def beyond(rng, size):
    """An address that is not canonical, or an access that leaves the canonical range or wraps past 2^64."""
    k = rng.below(4)
    if k == 0 and size > 1: return TOP - 1 - rng.below(size - 1)
    if k == 1 and size > 1: return 2**64 - 1 - rng.below(size - 1)
    if k == 2: return rng.pick([TOP, 2**64 - TOP - size, 2**63, 2**63 - size, 2**48]) + 8 * rng.below(8) * (rng.below(2))
    return TOP + rng.below(2**64 - 2 * TOP - size)


def solve(rng, i, regs, target, pinned):
    """Give the address registers values that make the operand's address `target`, or near it if the scale does not
    divide. Pinned registers keep their value."""
    if i.rip: return
    b, x, s = i.base, i.index, i.scale
    if x in pinned: x = None
    if b is not None and b == x and b not in pinned: regs[b] = ((target - i.disp) & M64) // (1 + s); return
    if b is not None and b not in pinned:
        if x is not None: regs[x] = rng.value()
        rest = regs[i.index] * s if i.index is not None else 0
        regs[b] = (target - i.disp - rest) & M64
    elif x is not None:
        regs[x] = ((target - i.disp - (regs[b] if b is not None else 0)) // s) & M64


def pages_of(at, size):
    return {(at + k & M64) >> 12 for k in range(0, size)} if size else set()


def put(rng, regs, i, n, bits, v):
    """Write v into the low `bits` of register n, or into ah to bh; the rest of the register is random."""
    if bits == 8 and i.rex is None and 4 <= n < 8:
        n -= 4
        regs[n] = regs[n] & ~0xFF00 | v << 8
    elif bits == 64: regs[n] = v
    else: regs[n] = v | rng.pick([0, regs[n] >> bits, (1 << 64 - bits) - 1]) << bits


def near(rng, v, bits):
    """A number with a relation to v, for equal operands and for carries."""
    return rng.pick([v, v + 1, v - 1, ~v, -v, 1 - v, v ^ 1 << bits - 1]) & (1 << bits) - 1


def state(rng, f, i, stratum, number, a):
    """The state of one case, or Again."""
    n, bits = len(i.bytes), i.src_width or i.width
    regs = [rng.getrandbits(64) if rng.chance(70) else rng.pick(EDGES) for _ in range(16)]
    flags = rng.getrandbits(6)
    how = None
    if stratum == "shape":
        k = number - a.shape
        how = "aligned" if k < 0 else ["line", "lines", "pages"][k % 3]
    rip = None
    if i.rip and (stratum != "rip" or rng.chance(50)) and i.bytes in a.where: rip = rng.pick(a.where[i.bytes])

    # which access has the property of the stratum: the operand, the stack, or for a jump the target
    accesses = ([] if not f.size else ["operand"]) + ([] if f.stack is None else ["stack"])
    special = None
    if stratum in ("unmapped", "rights", "noncanonical"):
        able = [x for x in accesses if stratum != "rights" or (x == "operand" and f.writes) or (x == "stack" and f.stack)]
        if stratum == "noncanonical" and f.jump: able.append("target")
        special = rng.pick(able)
    pinned = set()
    if f.stack is not None:
        s = beyond(rng, 8) if stratum == "noncanonical" and special == "stack" else place(rng, 8, how)
        regs[4] = s - f.stack & M64
        pinned = {4}
    if stratum == "unmapped" and rng.chance(40): how = "pages"
    if f.size:
        if stratum == "noncanonical" and special == "operand": t = beyond(rng, f.size)
        else: t = place(rng, f.size, how)
        if i.rip:
            if rip is None: rip = t - i.disp - n & M64
        solve(rng, i, regs, t, pinned)

    # values
    ops, ks = [], f.kinds.split(",")                    # (bits, setter)
    addressed = {r for r in (i.base, i.index) if r is not None} | pinned
    free = lambda r, b: r is not None and (r - 4 if b == 8 and i.rex is None and 4 <= r < 8 else r) not in addressed
    data = {}
    if i.mem and f.touches: ops.append((8 * f.size, "mem"))
    if i.rm is not None: ops.append((bits, i.rm))
    if i.reg is not None and ("r" in "".join(k[0] for k in ks)) and i.op not in (0x80, 0x81, 0x83, 0xC1, 0xD1, 0xD3, 0xC6, 0xC7, 0xF6, 0xF7, 0xFF, 0x0F18) \
            and not 0x0F90 <= i.op < 0x0FA0: ops.append((i.width, i.reg))
    if f.mn[:3] == "mul": ops.append((i.width, 0))
    last = i.imm
    for b, where in ops:
        v = near(rng, last, b) if last is not None and rng.grid is None and rng.chance(25) else rng.value(b)
        last = v
        if where == "mem": data["mem"] = v
        elif free(where, b): put(rng, regs, i, where, b, v)
    if "cl" in ks and 1 not in addressed:
        c = number % 256 if rng.grid is not None else rng.pick(COUNTS) if rng.chance(40) else rng.getrandbits(8)
        regs[1] = regs[1] & ~255 | c
    if f.bsr:
        zero = stratum == "bsr-zero"
        if zero:
            if i.mem: data["mem"] = 0
            elif i.width == 64: regs[i.rm] = 0
            else: regs[i.rm] &= ~((1 << i.width) - 1)
        elif not (data["mem"] if i.mem else regs[i.rm] & (1 << i.width) - 1): raise Again
    if f.div:
        mask = (1 << i.width) - 1
        low = lambda r: regs[r] & mask
        if stratum == "divide" and number % 2 == 0: regs[i.rm] &= ~mask
        d = low(i.rm)
        if stratum == "divide" and number % 2 == 0: pass
        elif stratum == "divide":
            if d == 0: raise Again
            if i.rm != 2: regs[2] = regs[2] & ~mask | d + rng.below(mask - d + 1) * rng.below(2)
        else:
            if d == 0 or i.rm == 2: raise Again
            regs[2] = regs[2] & ~mask | (low(2) % d if rng.chance(70) else d - 1)

    # the jump, the address of the code
    if i.rel is not None:
        if special == "target":
            if i.rel <= 0: raise Again
            rip = TOP + rng.below(i.rel) - i.rel - n
        elif i.bytes in a.where and rng.chance(50): rip = rng.pick(a.where[i.bytes])
        else: rip = LOW + rng.below(LAST - LOW) if rng.chance(50) else 0x401000 + rng.below(2**30)
        goal = rip + n + i.rel
        if special != "target" and not LOW <= goal < LAST: raise Again
    if rip is None:
        rip = rng.pick(a.where[i.bytes]) if i.bytes in a.where and rng.chance(50) else rng.pick([0x401000 + rng.below(2**20), LOW + rng.below(LAST - LOW)])
    if f.mn == "retq":
        data["stack"] = beyond(rng, 1) if special == "target" else rng.pick([0x401000 + rng.below(2**20), LOW + rng.below(LAST - LOW)])
        if special == "target" and TOP > data["stack"]: raise Again
    elif f.stack == 0: data["stack"] = rng.value()
    if not LOW <= rip <= LAST and special != "target": raise Again

    # memory
    spans = {}
    if f.size: spans["operand"] = (i.ea(regs, rip), f.size)
    if f.stack is not None: spans["stack"] = (regs[4] + f.stack & M64, 8)
    outside = lambda s: s[0] < LOW or s[0] + s[1] > LAST
    for k, s in spans.items():
        if stratum == "noncanonical" and special == k:
            last_byte = s[0] + s[1] - 1
            if (s[0] < TOP and last_byte < TOP) or (s[0] >= 2**64 - TOP and last_byte < 2**64): raise Again
        elif outside(s): raise Again
    if stratum == "shape":
        for at, size in spans.values():
            real = "aligned" if at % size == 0 else "pages" if at % 4096 + size > 4096 else "lines" if at % 64 + size > 64 else "line"
            if size > 1 and real != how: raise Again
    present = set().union(*(pages_of(*s) for s in spans.values())) if spans else set()
    if present & pages_of(rip, n): raise Again           # the code lies on pages of its own
    if stratum == "main" and i.rip and not a.each_encoding: raise Again                        # `rip` has its own stratum
    if stratum == "rip" and not i.rip: raise Again
    gone, plain = set(), set()
    if stratum == "unmapped":
        ps = sorted(pages_of(*spans[special]))
        gone = {rng.pick(ps)} if rng.chance(50) else set(ps)
    if stratum == "rights":
        ps = sorted(pages_of(*spans[special]))
        plain = {rng.pick(ps)} if rng.chance(50) else set(ps)
    if stratum == "noncanonical" and special != "target" and rng.chance(50): gone = pages_of(*spans[special])
    over = {}
    for k, key in (("operand", "mem"), ("stack", "stack")):
        if key in data and k in spans:
            for j in range(spans[k][1]): over.setdefault(spans[k][0] + j & M64, data[key] >> 8 * j & 255)
    fill = rng.getrandbits(8)
    mem = [{"base": hex(p << 12), "perm": "r--" if p in plain else "rw-", "fill": fill + k & 255,
            "over": [[hex(x), v] for x, v in sorted(over.items()) if x >> 12 == p]} for k, p in enumerate(sorted(present - gone))]
    return {"regs": {r: hex(v) for r, v in zip(REGS, regs)}, "rip": hex(rip), "flags": flags, "df": False, "mem": mem}


def case(f, stratum, number, seed, a, encoding=None):
    """The case of this number. `seed` 0 is the grid."""
    for attempt in range(2000):
        rng = Rng(f"{seed}/{f.name}/{stratum}/{number}/{attempt}" + ("/" + encoding.hex() if encoding else ""))
        g = number + attempt // 20                       # a value that the form cannot have is passed over
        if seed == 0: rng.grid = [EDGES[g % len(EDGES)], EDGES[(g // len(EDGES) * 7 + g * 5) % len(EDGES)]]
        own = a.real.get(f.form, [])
        if stratum == "rip": own = [b for b in own if X.parse(b).rip]
        else: own = [b for b in own if a.each_encoding or not a.rips[b]]
        real = encoding or own and rng.chance(50)
        grid, rng.grid = rng.grid, None
        i = X.parse(encoding or rng.pick(own)) if real else made(rng, f.form, stratum == "rip")
        rng.grid = grid
        if seed == 0 and i.imm is not None and not real:      # the grid reaches the immediate too
            size = len(i.bytes) - i.at["imm"]
            v = number % 256 if f.mn[:2] == "sh" or f.mn[:2] == "sa" else EDGES[(number * 11 + number // 3) % len(EDGES)]
            i = X.parse(i.bytes[:i.at["imm"]] + (v & (1 << 8 * size) - 1).to_bytes(size, "little"))
        try:
            s = state(rng, f, i, stratum, number, a)
        except Again:
            continue
        return {"form": f.name, "stratum": stratum, "seed": seed, "case": number, "from": "binary" if real else "made",
                "bytes": i.bytes.hex(), "state": s}
    raise SystemExit(f"no case found for {f.name} {stratum} {number} {encoding and encoding.hex()}")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name, n in ("seed", 20261229), ("main", 1000), ("grid", 256), ("other", 200), ("h5", 1000), ("shape", 200), ("each-encoding", 0):
        p.add_argument("--" + name, type=int, default=n)
    p.add_argument("--part", default="0/1")
    p.add_argument("--strata"); p.add_argument("--forms"); p.add_argument("--case", type=int)
    p.add_argument("--binary", type=pathlib.Path, default=pathlib.Path(os.environ.get("DOPPIO_BIN") or X.W / "src/doppio/checker/bin/doppio"))
    a = p.parse_args()
    if a.seed == 0: p.error("seed 0 is reserved for the grid")
    part, parts = map(int, a.part.split("/"))
    a.where, a.real, a.rips = {}, {}, {}
    for base, code in X.segments(a.binary):
        at = 0
        while at < len(code):
            i = X.parse(code[at:at + 15])
            if i.bytes not in a.where: a.real.setdefault(i.form, []).append(i.bytes); a.rips[i.bytes] = i.rip
            a.where.setdefault(i.bytes, []).append(base + at)
            at += len(i.bytes)
    wanted = set(a.forms.split(";")) if a.forms else None
    for form in X.forms():
        f = Form(form)
        if wanted and f.name not in wanted: continue
        def emit(stratum, number, seed, encoding=None):
            if number % parts == part and a.case in (None, number):
                print(json.dumps(case(f, stratum, number, seed, a, encoding), separators=(",", ":")))
        if a.each_encoding:
            for k, e in enumerate(a.real[form]):
                # a divide by rdx always faults, which is right but not a case of `main`
                for j in range(a.each_encoding): emit("rip" if a.rips[e] else "main", k * a.each_encoding + j, a.seed, e)
            continue
        for stratum, count in f.strata(a):
            if a.strata and stratum not in a.strata.split(","): continue
            for number in range(count): emit(stratum, number, a.seed)
            if stratum == "main":
                for number in range(a.grid): emit(stratum, number, 0)


if __name__ == "__main__":
    main()
