#!/usr/bin/env python3
"""gen.py --cases N --seed S [--part I/N] [--forms A,B] [--out FILE]     cases for the planted-error runs

A second case generator, written without reading the one in compare/. Encodings and states are made here from the
opcode map. For each of the 170 forms it writes N cases of the stratum `main` and N/5 (at least 10) of each other
stratum that applies. A form's cases depend only on the seed, the form and the case number, so parts can run apart.

Known to lean towards errors: operands take edge values about half of the time, two operands are equal in one case of
eight, and an access crosses a page end in one of ten. It was written after notes/PLANTED.tsv by the same author.
"""
import argparse, hashlib, json, pathlib, random, sys

W = pathlib.Path(__file__).resolve().parent.parent
REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
M64 = 2**64
TOP = 2**47
EDGES = [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 2**63 - 1, 2**63, M64 - 1, M64 - 2]
CC = {"b": 2, "ae": 3, "e": 4, "ne": 5, "be": 6, "a": 7, "s": 8, "ns": 9, "l": 12, "ge": 13, "le": 14, "g": 15}
BIN = {"add": 0, "or": 1, "adc": 2, "sbb": 3, "and": 4, "sub": 5, "xor": 6, "cmp": 7}
F7 = {"not": 2, "neg": 3, "mul": 4, "div": 6}
SH = {"shl": 4, "shr": 5, "sar": 7}
SUFFIX = {"b": 8, "w": 16, "l": 32, "q": 64}


RSP_BASE = False
SHAPE = False


class Again(Exception):
    """The random choices do not fit together."""


def forms():
    for l in (W / "notes/FORMS.tsv").read_text().splitlines()[1:]:
        m, o, *_ = l.split("\t")
        yield m, o


def split(m):
    """Root and width in bits of a mnemonic."""
    if m in ("movzbl", "movzwl", "movslq", "movabsq", "prefetcht0", "callq", "retq", "syscall"):
        return m, 64
    if m[0] == "j":
        return m, 64
    if m.startswith("set"):
        return m, 8
    return m[:-1], SUFFIX[m[-1]]


class Gen:
    def __init__(self, m, ops, stratum, rng):
        self.m, self.ops, self.stratum, self.r = m, ops, stratum, rng
        self.root, self.w = split(m)
        self.regs = [self.val() for _ in range(16)]
        self.fixed = set()
        self.rip = rng.choice([0x401000, 0x10000 + rng.getrandbits(30), rng.getrandbits(46) + 0x10000, 0x401FFA])
        self.flags = rng.randrange(64)
        self.pages = {}
        self.poke = {}
        self.rip_operand = None
        low = rng.random() < 0.5
        self.page = (rng.randrange(0x10, 0x70000) if low else rng.randrange(0x10, 2**35 - 8)) * 4096
        if self.page <= self.rip < self.page + 8192:
            raise Again

    # Values
    def val(self):
        r = self.r
        k = r.random()
        if k < 0.35:
            return r.choice(EDGES)
        if k < 0.5:
            return (r.choice(EDGES) + r.choice([-1, 1])) % M64
        if k < 0.65:
            return r.getrandbits(r.choice([4, 8, 16, 32]))
        return r.getrandbits(64)

    def signed(self, bits):
        v = self.val() % 2**bits
        return v - 2**bits if v >> (bits - 1) else v

    def set(self, n, v, bits=64, high=False):
        """Fixes the low bits of a register, keeping the rest."""
        if n in self.fixed:
            raise Again
        if high:
            self.regs[n] = self.regs[n] & ~0xff00 | (v & 0xff) << 8
        elif bits == 64:
            self.regs[n] = v % M64
        else:
            mask = 2**bits - 1
            self.regs[n] = self.regs[n] & ~mask | v & mask

    # Memory
    def place(self, size):
        """An address for `size` bytes, by stratum. Maps the pages around it."""
        r, s, p = self.r, self.stratum, self.page
        if s == "noncanonical":
            p = TOP - 4096
            self.pages[p] = "rw-"
            t = r.choice([TOP - size, TOP - 1, TOP - size // 2 or TOP, TOP, TOP + r.getrandbits(40), M64 - TOP - 1, 2**63, TOP - size + 1])
        elif s == "unmapped":
            t = r.choice([p + 4096 - r.randrange(1, size), p + r.randrange(4096, 8192)]) if size > 1 else p + r.randrange(4096, 8192)
            if r.random() < 0.3:
                t = p - r.randrange(1, size + 1)
            self.pages[p] = "rw-"
        else:
            self.pages[p] = self.pages[p + 4096] = "rw-"
            if size > 1 and r.random() < (0.5 if s == "shape" else 0.1):
                t = p + 4096 - r.randrange(1, size)
            elif s == "shape" and r.random() < 0.3:
                t = p + 64 * r.randrange(1, 60) - r.randrange(1, size + 1)
            else:
                t = p + r.choice([0, 8 * r.randrange(1020), r.randrange(8192 - size), 8192 - size])
            if s == "rights":
                self.pages[p] = self.pages[p + 4096] = r.choice(["r--", "r--", "r-x"])
        return t

    def write(self, t, v, size):
        for i in range(size):
            self.poke[(t + i) % M64] = v >> (8 * i) & 255

    def address(self, t):
        """An addressing form whose value is `t`: (mod, rm, rest of the bytes, rex x, rex b)."""
        r = self.r
        if self.stratum == "rip":
            self.rip_operand = t
            return 0, 5, b"\0\0\0\0", 0, 0
        near = t if t < 2**63 else t - M64
        kinds = ["base", "base8", "base32", "sib", "sib8", "sib32", "index"] + (["abs"] if -2**31 <= near < 2**31 else [])
        k = r.choice(kinds)
        d = r.choice([-128, 127, -1, 1, 8, -8, r.randrange(-128, 128)]) if k.endswith("8") else \
            r.choice([self.signed(32), r.randrange(-4096, 4096)]) if k.endswith("32") else 0
        if k in ("index", "abs"):
            d = near if k == "abs" else self.signed(32)
        mod = {"8": 1, "2": 2}.get(k[-1], 0)
        disp = b"" if not mod and k not in ("index", "abs") else d.to_bytes(1 if mod == 1 else 4, "little", signed=True)
        if k == "abs":
            return 0, 4, bytes([r.randrange(4) << 6 | 4 << 3 | 5]) + disp, 0, r.randrange(2)
        s = r.randrange(4)
        if k == "index":
            x = r.choice([n for n in range(16) if n != 4])
            if (near - d) % 2**s:
                raise Again
            self.set(x, (near - d) >> s)
            self.fixed.add(x)
            return 0, 4, bytes([s << 6 | (x & 7) << 3 | 5]) + disp, x >> 3, r.randrange(2)
        if RSP_BASE and 4 in self.fixed:                # added after the main run, see notes/PLANTED-LOCK.txt
            d = near - self.regs[4]
            if not -2**31 <= d < 2**31:
                raise Again
            return 2, 4, b"\x24" + d.to_bytes(4, "little", signed=True), 0, 0
        b = r.randrange(16)
        if not mod and b & 7 == 5:
            raise Again
        if k.startswith("base"):
            self.set(b, t - d)
            self.fixed.add(b)
            if b & 7 == 4:
                return mod, 4, b"\x24" + disp, 0, b >> 3
            return mod, b & 7, disp, 0, b >> 3
        x = r.choice([n for n in range(16) if n not in (4, b)])
        i = self.val() if r.random() < 0.5 else r.randrange(64)
        self.set(x, i)
        self.set(b, t - d - (i << s))
        self.fixed |= {b, x}
        return mod, 4, bytes([s << 6 | (x & 7) << 3 | b & 7]) + disp, x >> 3, b >> 3

    # Encoding
    def encode(self, op, w, field, rm, imm=b"", rex=False, opsize=None):
        """`rm` is a register number or the result of `address`. `field` is the reg field."""
        if isinstance(rm, int):
            mod, low, tail, x, b = 3, rm & 7, b"", 0, rm >> 3
        else:
            mod, low, tail, x, b = rm
        r = (w == 64) << 3 | (field >> 3) << 2 | x << 1 | b
        pre = b"\x66" if w == 16 else b""
        if r or rex or self.r.random() < 0.05 and not self.noRex:
            pre += bytes([0x40 | r])
        code = pre + op + bytes([mod << 6 | (field & 7) << 3 | low]) + tail + imm
        if self.rip_operand is not None:
            d = self.rip_operand - self.rip - len(code)
            at = len(code) - len(imm) - 4
            code = code[:at] + d.to_bytes(4, "little", signed=True) + code[at + 4:]
        return code

    noRex = False

    def reg8(self, others=()):
        """A byte register: (field number, needs REX, register, is a high byte)."""
        n = self.r.randrange(20)
        if n >= 16:
            self.noRex = True
            return n - 12, False, n - 16, True
        return n, 4 <= n < 8, n, False

    def operand_reg(self, w):
        if w == 8:
            return self.reg8()
        n = self.r.randrange(16)
        return n, False, n, False

    def load(self, reg, v, w):
        if reg[2] not in self.fixed:
            self.set(reg[2], v, w, reg[3])

    def make(self):
        r, m, root, w, ops = self.r, self.m, self.root, self.w, self.ops
        kinds = [] if ops == "-" else ops.split(",")
        a, b = self.val(), self.val()
        if r.random() < 0.125:
            b = a
        if self.stratum == "rip":
            self.rip = max(0x10000, self.page + r.randrange(-2**30, 2**30))
            if self.page - 16 <= self.rip < self.page + 8192 or self.rip >= TOP - 8192:
                raise Again
        # rsp points into mapped memory in most cases, whatever the form.
        stack = root in ("push", "pop", "callq", "retq")
        if stack:
            size = 8
            down = root in ("push", "callq")
            t = self.place(8) if ops != "m64" or self.stratum in ("unmapped", "rights") else self.page + 8 * r.randrange(1, 1000)
            self.set(4, t + 8 if down else t)
            self.fixed.add(4)
            self.write(t, r.getrandbits(64), 8)
        if root == "syscall":
            return b"\x0f\x05"
        if root in ("callq", "jmp") or root[0] == "j":
            d = self.signed(32) if r.random() < 0.7 else r.choice([0, 1, -5, 5, 16])
            short = root != "callq" and r.random() < 0.4
            if short:
                d = r.choice([0, 127, -128, r.randrange(-128, 128)])
            if self.stratum == "noncanonical":
                self.rip = TOP - r.randrange(16, 4096)
                d = r.randrange(4096, 2**31)
                short = False
                if root == "callq":
                    self.regs[4], self.pages = self.page + 4096, {self.page: "rw-"}
            elif not 0x10000 <= self.rip + d < TOP - 4096:
                raise Again
            db = d.to_bytes(1 if short else 4, "little", signed=True)
            if root == "callq":
                return b"\xe8" + db
            if root == "jmp":
                return (b"\xeb" if short else b"\xe9") + db
            c = CC[root[1:]]
            return (bytes([0x70 + c]) if short else bytes([0x0f, 0x80 + c])) + db
        if root == "retq":
            v = r.choice([r.randrange(0x10000, TOP - 4096), 0x401000 + r.randrange(4096)])
            if self.stratum == "noncanonical":
                self.regs[4], self.pages = self.page, {self.page: "rw-"}
                self.poke = {}
                v = r.choice([TOP, M64 - TOP - 1, r.getrandbits(64) | TOP * 2])
                self.write(self.page, v, 8)
            else:
                self.write(self.regs[4], v, 8)
            return b"\xc3"
        if root in ("push", "pop") and kinds[0] == "r64":
            n = r.randrange(16) if r.random() < 0.85 else 4
            if root == "pop":
                self.write(self.regs[4], a, 8)
            else:
                self.load((n, 0, n, False), a, 64)
            return (b"\x41" if n > 7 else b"") + bytes([(0x50 if root == "push" else 0x58) + (n & 7)])
        if root == "push" and kinds[0] == "imm":
            return b"\x6a" + (a % 256).to_bytes(1, "little")
        if root == "bswap":
            n = r.randrange(16)
            self.set(n, a)
            rex = (w == 64) << 3 | n >> 3
            return (bytes([0x40 | rex]) if rex else b"") + bytes([0x0f, 0xc8 + (n & 7)])
        if root == "movabsq":
            n = r.randrange(16)
            return bytes([0x48 | n >> 3, 0xb8 + (n & 7)]) + a.to_bytes(8, "little")
        if root == "prefetcht0":
            return self.encode(b"\x0f\x18", 32, 1, self.address(self.place(1)))
        if root == "div":
            return self.div(kinds[0])
        # Operands: AT&T order, so the source is first.
        mem = next((k for k in kinds if k[0] == "m"), None)
        rm = None
        if mem:
            size = int(mem[1:]) // 8
            if root == "lea":
                t = r.choice([self.val(), self.page + r.randrange(4096)]) if self.stratum != "rip" else self.page + r.randrange(4096)
            else:
                t = self.place(size)
                self.write(t, a, size)
            rm = self.address(t)
        imm = kinds[0] == "imm"
        low = 2 if w == 16 else 4
        if root in ("shl", "shr", "sar"):
            n = r.randrange(16)
            self.set(n, a)
            if len(kinds) == 1:
                return self.encode(b"\xd1", w, SH[root], n)
            c = r.choice([0, 1, w - 1, w, w + 1, 31, 32, 33, 63, 64, 65, 255]) if r.random() < 0.4 else r.randrange(256)
            if kinds[0] == "cl":
                if n != 1:
                    self.set(1, c, 8)
                return self.encode(b"\xd3", w, SH[root], n)
            return self.encode(b"\xc1", w, SH[root], n, bytes([c]))
        if root == "imul" and imm:
            d = self.operand_reg(w)
            if rm is None:
                s = self.operand_reg(w)
                self.load(s, a, w)
                rm = s[0]
            v = b % 2**w
            v = v - 2**w if v >> (w - 1) else v
            if -128 <= v < 128 and r.random() < 0.7:
                return self.encode(b"\x6b", w, d[0], rm, v.to_bytes(1, "little", signed=True))
            v = (v + 2**31) % 2**32 - 2**31
            return self.encode(b"\x69", w, d[0], rm, v.to_bytes(4, "little", signed=True))
        if len(kinds) == 1:
            if rm is None:
                n, rex, _, high = x = self.operand_reg(w)
                self.load(x, a, w)
                rm = n
            else:
                rex = False
            if root.startswith("set"):
                return self.encode(bytes([0x0f, 0x90 + CC[root[3:]]]), 8, 0, rm, rex=rex)
            if root in F7:
                return self.encode(b"\xf7", w, F7[root], rm)
            if root in ("inc", "dec"):
                return self.encode(b"\xff", w, root == "dec", rm)
            if root == "push":
                return self.encode(b"\xff", 32, 6, rm)
            raise KeyError(m)
        if imm:
            v = b % 2**w
            v = v - 2**w if v >> (w - 1) else v
            rex = False
            acc = False
            if rm is None:
                n, rex, _, high = x = self.operand_reg(w)
                if root != "mov" and r.random() < 0.15:
                    n, rex, x, acc = 0, False, (0, False, 0, False), True
                self.load(x, a, w)
                rm = n
            wide = (v + 2**31) % 2**32 - 2**31 if w == 64 else v
            full = wide.to_bytes(min(w // 8, 4), "little", signed=True)
            short = (v + 128) % 256 - 128 if r.random() < 0.1 else v
            byte = w > 8 and -128 <= short < 128 and r.random() < 0.7
            pre = (b"\x66" if w == 16 else b"") + (b"\x48" if w == 64 else b"")
            if root == "mov":
                if isinstance(rm, int) and w == 32 and r.random() < 0.6:
                    return (b"\x41" if rm > 7 else b"") + bytes([0xb8 + (rm & 7)]) + full
                return self.encode(b"\xc6" if w == 8 else b"\xc7", w, 0, rm, full, rex)
            if root == "test":
                if acc:
                    return pre + (b"\xa8" if w == 8 else b"\xa9") + full
                return self.encode(b"\xf6" if w == 8 else b"\xf7", w, 0, rm, full, rex)
            k = BIN[root]
            if acc and not byte:
                return pre + bytes([8 * k + (4 if w == 8 else 5)]) + full
            if byte:
                return self.encode(b"\x83", w, k, rm, short.to_bytes(1, "little", signed=True))
            return self.encode(b"\x80" if w == 8 else b"\x81", w, k, rm, full, rex)
        # A register and a register or memory operand.
        src, dst = kinds
        sw = {"movzbl": 8, "movzwl": 16, "movslq": 32}.get(root, w)
        rmIsSource = src[0] == "m" or (mem is None and (root in ("movzbl", "movzwl", "movslq", "imul", "bsr") or root.startswith("cmov")
                                                        or root not in ("test", "xchg") and r.random() < 0.5))
        fw = {"movzbl": 32, "movzwl": 32, "movslq": 64}.get(root, w)
        rex = False
        if rm is None:
            x = self.operand_reg(sw)
            rex, rm = x[1], x[0]
            self.load(x, a, sw)
            self.fixed_soft = x[2]
        f = self.operand_reg(fw)
        if (f[3] and (rex or not isinstance(rm, int) and (rm[3] or rm[4]) or isinstance(rm, int) and rm > 7)) or \
                (self.noRex and (f[1] or f[0] > 7 or rex or isinstance(rm, int) and rm > 7)) or self.noRex and fw != 8 and f[0] > 7:
            raise Again
        rex = rex or f[1]
        if root != "bsr":
            self.load(f, b, fw)
        if root == "bsr" and self.stratum == "bsr-zero":
            self.set(rm, 0, w)
        elif root == "bsr" and self.regs[rm] % 2**w == 0:
            self.set(rm, 1 << r.randrange(w), w)
        ew = w
        if root.startswith("cmov"):
            op = bytes([0x0f, 0x40 + CC[root[4:]]])
        elif root in ("movzbl", "movzwl"):
            op, ew = (b"\x0f\xb6" if sw == 8 else b"\x0f\xb7"), 32
        elif root == "movslq":
            op, ew = b"\x63", 64
        elif root == "imul":
            op = b"\x0f\xaf"
        elif root == "bsr":
            op = b"\x0f\xbd"
        elif root == "lea":
            op = b"\x8d"
        elif root == "xchg":
            op = b"\x87"
        elif root == "test":
            op = b"\x84" if w == 8 else b"\x85"
        elif root == "mov":
            op = bytes([0x88 + (w > 8) + 2 * rmIsSource])
        else:
            op = bytes([8 * BIN[root] + (w > 8) + 2 * rmIsSource])
        return self.encode(op, ew, f[0], rm, rex=rex)

    def div(self, kind):
        r, w = self.r, self.w
        n = r.randrange(16)
        b = self.val() % 2**w
        q, rem = self.val() % 2**w, self.val()
        if self.stratum == "divide":
            b = 0 if r.random() < 0.5 else b or 1
            hi, lo = (self.val() % 2**w, self.val() % 2**w)
            if b:                                            # the quotient does not fit exactly if hi >= b
                hi = r.choice([b, 2**w - 1, r.randrange(b, 2**w)])
        else:
            b = b or 1
            x = q * b + rem % b
            hi, lo = x >> w, x % 2**w
        if n in (0, 2):
            # The divisor is half of the dividend. rax: fits if rdx < rax. rdx: never fits, or is zero.
            if self.stratum == "divide":
                if n == 0:
                    lo, hi = b, hi
                else:
                    hi = b
            elif n == 0:
                lo, hi = b, self.val() % b
            else:
                raise Again
        else:
            self.set(n, b, w)
        self.set(0, lo, w)
        self.set(2, hi, w)
        return self.encode(b"\xf7", w, 6, n)

    def case(self):
        code = self.make()
        assert len(code) <= 15, (self.m, self.ops, code.hex())
        if not self.pages:                                   # one page that nothing should touch
            self.pages[self.page] = "rw-"
        mem = []
        for p in sorted(self.pages):
            over = sorted((a, v) for a, v in self.poke.items() if a // 4096 * 4096 == p)
            mem.append({"base": hex(p), "perm": self.pages[p], "fill": self.r.choice([0, 0xff, 0x80, self.r.randrange(256)]),
                        "over": [[hex(a), v] for a, v in over]})
        return {"bytes": code.hex(), "state": {"regs": {n: hex(v) for n, v in zip(REGS, self.regs)}, "rip": hex(self.rip),
                                               "flags": self.flags, "df": False, "mem": mem}}


def strata(m, ops):
    root, _ = split(m)
    mem = ("m" in ops and root not in ("lea", "prefetcht0")) or root in ("push", "pop", "callq", "retq")
    writes = root in ("push", "callq") or (ops[-3:-1] + ops[-1:]).find("m") >= 0 and ops.split(",")[-1][0] == "m" and \
        root not in ("cmp", "test", "mul", "prefetcht0")
    out = ["main"]
    if root == "div":
        out.append("divide")
    if root == "bsr":
        out.append("bsr-zero")
    if mem:
        out += ["unmapped"] + ["shape"] * SHAPE
    if (m, ops) in (("cmpq", "m64,r64"), ("leaq", "m64,r64"), ("movq", "m64,r64")):
        out.append("rip")
    if writes:
        out.append("rights")
    if mem or root[0] == "j":
        out.append("noncanonical")
    return out


def cases(m, ops, count, seed):
    form = f"{m} {ops}"
    number = 0
    for s in strata(m, ops):
        n = count if s == "main" else max(10, count // 5)
        for i in range(n):
            k = 0
            while True:
                h = hashlib.sha256(f"{seed}|{form}|{s}|{i}|{k}".encode()).digest()
                try:
                    c = Gen(m, ops, s, random.Random(int.from_bytes(h[:16], "big"))).case()
                    break
                except Again:
                    k += 1
            yield dict(form=form, stratum=s, seed=seed, case=number, **c)
            number += 1


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--cases", type=int, default=100); p.add_argument("--seed", type=int, default=1)
    p.add_argument("--part", default="0/1"); p.add_argument("--forms"); p.add_argument("--out")
    p.add_argument("--shape", action="store_true", help="add the stratum `shape`, which is slow and often runs out of its budget")
    p.add_argument("--rsp-base", action="store_true", help="address memory from rsp in forms that have already used rsp for the stack")
    a = p.parse_args()
    global SHAPE, RSP_BASE
    RSP_BASE = a.rsp_base
    SHAPE = a.shape
    i, n = map(int, a.part.split("/"))
    out = open(a.out, "w") if a.out else sys.stdout
    wanted = a.forms.split(";") if a.forms else None
    for k, (m, ops) in enumerate(f for f in forms() if f[0] != "syscall"):
        if k % n == i and (wanted is None or f"{m} {ops}" in wanted):
            for c in cases(m, ops, a.cases, a.seed):
                out.write(json.dumps(c, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
