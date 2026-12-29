#!/usr/bin/env python3
"""gen_corners.py [--seed N] [--count N] [--part I/N] [--classes a,b] [--list] [--out FILE[.gz]]

Corner cases for the Kraken / Rattle cross-check: states where the two sources differ in how they are written, or where
x86 has a rule that is easy to get wrong. The cases are chosen on purpose, so they are never part of a sample size n
(notes/RULE-CHANGES.md, C1). One JSON object on a line, as harness/Run.lean and cpu/cases.py read them, plus two fields
that both ignore: `class`, the corner class, and `text`, the instruction this script meant to encode. compare/corners.py
checks `text` against what both decoders print, so a mistake of the encoder below cannot pass unseen.

--seed   every class and form has its own generator, seeded by "seed/class/form": cases do not depend on --classes
--count  random cases of each kind in the classes marked R below (1000); the other classes have a fixed size
--part   cases whose number is I modulo N, for runs in parallel. Case numbers are the same for every split.

The 171 forms come from notes/FORMS.tsv. Forms named "extra ..." are not in Doppio's binary, but Doppio's decoder reads
them. They count for no hypothesis.
"""
import argparse, gzip, itertools, json, pathlib, random, sys

W = pathlib.Path(__file__).resolve().parent.parent
R64 = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + [f"r{i}" for i in range(8, 16)]
M64 = 2**64 - 1
RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI = range(8)
WIDTH = {"b": 8, "w": 16, "l": 32, "q": 64}
BINARY = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"]
CC = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
CCTEXT = ["o", "no", "c", "nc", "z", "nz", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
TOP = 2**47                                         # the first address that is not canonical
EXTRA = """xchgq r64,m64;xchgl r32,m32;xchgw r16,m16;xchgl r32,r32;xchgw r16,r16;divl m32;divq m64;divw r16;mull r32;mulw r16
imulw r16,r16;imull r32,r32;bsrw r16,r16;bsrq m64,r64;bsrl m32,r32;bswapw r16;shlq cl,m64;shrl imm,m32;sarq cl,m64;sarl imm,r32
sarq cl,r64;sarl cl,r32;shrl cl,r32;shlw cl,r16;shrw cl,r16;sarw cl,r16;incl m32;incl r32;decl r32;notq m64;negq m64
xorq r64,m64;adcl r32,r32;sbbl r32,r32;adcb r8,r8;sbbb r8,r8;addb r8,r8;subb imm,r8;addw r16,r16;notw r16;negw r16;seto r8
setno r8;setae r8;setbe r8;seta r8;sets r8;setns r8;setp r8;setnp r8;setl r8;setge r8;setle r8;setg r8;setb m8;cmovol r32,r32
cmovnol r32,r32;cmovbel r32,r32;cmovsl r32,r32;cmovnsl r32,r32;cmovpl r32,r32;cmovnpl r32,r32;cmovll r32,r32;cmovgel r32,r32
cmovlel r32,r32;cmovgl r32,r32;cmovnew r16,r16;cmovnel m32,r32;jo label;jno label;jp label;jnp label;movb imm,r8;movb r8,r8
movzbq r8,r64""".replace("\n", ";").split(";")


# ---- Forms -------------------------------------------------------------------------------------------------------------

class Form:
    """op, operand width w, operand kinds in AT&T order, width mw of the memory operand, what it does to memory."""

    def __init__(self, mnemonic, operands, extra=False):
        self.name = ("extra " if extra else "") + f"{mnemonic} {operands}"
        self.extra, self.sw = extra, None
        kinds = [] if operands == "-" else operands.split(",")
        m = mnemonic
        if m in ("callq", "retq", "jmp", "syscall", "prefetcht0", "pushq", "popq"):
            self.op, self.w = m.rstrip("q") if m != "prefetcht0" else m, 64
        elif m[0] == "j":
            self.op, self.cc, self.w = "j", CC.index(m[1:]), 64
        elif m == "movabsq":
            self.op, self.w = "movabs", 64
        elif m == "movslq":
            self.op, self.w, self.sw = "movsx", 64, 32
        elif m.startswith("movz"):
            self.op, self.w, self.sw = "movzx", WIDTH[m[5]], WIDTH[m[4]]
        elif m.startswith("set"):
            self.op, self.cc, self.w = "set", CC.index(m[3:]), 8
        elif m.startswith("cmov"):
            self.op, self.cc, self.w = "cmov", CC.index(m[4:-1]), WIDTH[m[-1]]
        else:
            self.op, self.w = m[:-1], WIDTH[m[-1]]
        self.kinds = ["r" if k[0] == "r" else "m" if k[0] == "m" else "cl" if k == "cl" else "rel" if k == "label" else "i"
                      for k in kinds]
        if self.op in ("shl", "shr", "sar") and len(self.kinds) == 1:
            self.kinds = ["one"] + self.kinds
        self.mw = self.sw or (8 if self.op == "prefetcht0" else self.w)
        self.mem = None                             # r read, w write, u update
        if "m" in self.kinds and self.op not in ("lea", "prefetcht0"):
            last = self.kinds[-1] == "m"
            self.mem = "r" if not last or self.op in ("cmp", "test", "push", "mul", "div") else \
                "w" if self.op in ("mov", "set") else "u"
        self.stack = {"push": "w", "call": "w", "pop": "r", "ret": "r"}.get(self.op)
        self.implicit = {"mul": [RAX, RDX], "div": [RAX, RDX]}.get(self.op, []) + ([RCX] if "cl" in self.kinds else []) + \
            ([RSP] if self.stack else [])

    def accesses(self):
        """(which, kind, bytes)"""
        return ([("operand", self.mem, self.mw // 8)] if self.mem else []) + \
            ([("stack", self.stack, 8)] if self.stack else [])


def forms():
    lines = (W / "notes/FORMS.tsv").read_text().splitlines()[1:]
    return [Form(*l.split("\t")[:2]) for l in lines] + [Form(*e.split(" "), extra=True) for e in EXTRA]


# ---- Encoder. Operands: ("r", number, high) ("m", base, index, scale, disp) ("i", signed) ("cl",) ("one",) ("rel", d) ----

def le(v, n):
    return (v % 2 ** (8 * n)).to_bytes(n, "little")


def fits(v, bits):
    return -2 ** (bits - 1) <= v < 2 ** (bits - 1)


def encode(f, ops, wide=False):
    """Bytes of the instruction. `wide` takes the longer of two encodings of a constant or a distance."""
    w, op, rex, needs = f.w, f.op, 0, False
    pre = b"\x66" if w == 16 else b""
    rexw = 8 if w == 64 and op not in ("push", "pop", "call", "ret", "j", "jmp", "prefetcht0", "syscall") else 0

    def r8(o, width):                               # number in ModRM, and whether a REX prefix is needed
        return (o[1] + 4, False) if len(o) > 2 and o[2] else (o[1], width == 8 and 4 <= o[1] < 8)

    def modrm(reg, rm, width):
        nonlocal rex, needs
        rex |= (reg >> 3) << 2
        if rm[0] == "r":
            n, need = r8(rm, width)
            needs |= need
            rex |= n >> 3
            return bytes([0xC0 | (reg & 7) << 3 | n & 7])
        _, base, index, scale, disp = rm
        top = (reg & 7) << 3
        if base == "rip":
            return bytes([top | 5]) + le(disp, 4)
        sib = index is not None or base is None or base & 7 == 4
        if base is None:
            mod, tail, b = 0, le(disp, 4), 5
        else:
            rex |= base >> 3
            b = base & 7
            mod, tail = (0, b"") if disp == 0 and b != 5 and not wide else (1, le(disp, 1)) if fits(disp, 8) and not wide \
                else (2, le(disp, 4))
        if not sib:
            return bytes([mod << 6 | top | b]) + tail
        x = 4 if index is None else index
        rex |= (x >> 3) << 1
        return bytes([mod << 6 | top | 4, {1: 0, 2: 1, 4: 2, 8: 3}[scale] << 6 | (x & 7) << 3 | b]) + tail

    def done(opcode, tail=b""):
        r = rex | rexw
        return pre + (bytes([0x40 | r]) if r or needs else b"") + opcode + tail

    def gen(opcode, reg, rm, tail=b"", width=w, regwidth=None):
        nonlocal needs
        n = reg
        if isinstance(reg, tuple):
            n, need = r8(reg, regwidth or width)
            needs |= need
        return done(opcode, modrm(n, rm, width) + tail)

    def short(opcode, o):
        nonlocal rex
        rex |= o[1] >> 3
        return done(opcode[:-1] + bytes([opcode[-1] + (o[1] & 7)]))

    iz = min(w // 8, 4)
    byte = 0 if w == 8 else 1
    dst, src = (ops[-1] if ops else None), (ops[0] if ops else None)
    if op == "ret": return b"\xc3"
    if op == "syscall": return b"\x0f\x05"
    if op == "call": return b"\xe8" + le(src[1], 4)
    if op == "jmp": return b"\xeb" + le(src[1], 1) if fits(src[1], 8) and not wide else b"\xe9" + le(src[1], 4)
    if op == "j":
        return bytes([0x70 + f.cc]) + le(src[1], 1) if fits(src[1], 8) and not wide else bytes([0x0F, 0x80 + f.cc]) + le(src[1], 4)
    if op == "push":
        return b"\x6a" + le(src[1], 1) if src[0] == "i" else short(b"\x50", src) if src[0] == "r" else gen(b"\xff", 6, src)
    if op == "pop": return short(b"\x58", src)
    if op == "bswap": return short(b"\x0f\xc8", src)
    if op == "prefetcht0": return gen(b"\x0f\x18", 1, src)
    if op == "set": return gen(bytes([0x0F, 0x90 + f.cc]), 0, src)
    if op == "cmov": return gen(bytes([0x0F, 0x40 + f.cc]), dst, src)
    if op == "bsr": return gen(b"\x0f\xbd", dst, src)
    if op == "lea": return gen(b"\x8d", dst, src)
    if op == "movsx": return gen(b"\x63", dst, src, width=32)
    if op == "movzx": return gen(b"\x0f\xb6" if f.sw == 8 else b"\x0f\xb7", dst, src, width=f.sw, regwidth=w)
    if op == "xchg": return gen(b"\x87", src, dst)
    if op == "movabs":
        b = short(b"\xb8", dst)
        return b + le(src[1], 8)
    if op in BINARY:
        k = BINARY.index(op)
        if src[0] == "i":
            if w == 8: return gen(b"\x80", k, dst, le(src[1], 1))
            return gen(b"\x83", k, dst, le(src[1], 1)) if fits(src[1], 8) and not wide else gen(b"\x81", k, dst, le(src[1], iz))
        return gen(bytes([8 * k + 2 + byte]), dst, src) if src[0] == "m" else gen(bytes([8 * k + byte]), src, dst)
    if op == "mov":
        if src[0] == "i":
            if dst[0] == "r" and w in (16, 32) and not wide:
                return short(b"\xb8", dst) + le(src[1], iz)
            return gen(bytes([0xC6 + byte]), 0, dst, le(src[1], iz))
        return gen(bytes([0x8A + byte]), dst, src) if src[0] == "m" else gen(bytes([0x88 + byte]), src, dst)
    if op == "test":
        return gen(bytes([0xF6 + byte]), 0, dst, le(src[1], iz)) if src[0] == "i" else gen(bytes([0x84 + byte]), src, dst)
    if op in ("not", "neg", "mul", "div"): return gen(bytes([0xF6 + byte]), {"not": 2, "neg": 3, "mul": 4, "div": 6}[op], src)
    if op in ("inc", "dec"): return gen(b"\xff", int(op == "dec"), src)
    if op == "imul":
        if len(ops) == 2: return gen(b"\x0f\xaf", dst, src)
        return gen(b"\x6b", dst, ops[1], le(src[1], 1)) if fits(src[1], 8) and not wide else gen(b"\x69", dst, ops[1], le(src[1], iz))
    if op in ("shl", "shr", "sar"):
        k = {"shl": 4, "shr": 5, "sar": 7}[op]
        return gen(b"\xd1", k, dst) if src[0] == "one" else gen(b"\xd3", k, dst) if src[0] == "cl" else gen(b"\xc1", k, dst, le(src[1], 1))
    raise ValueError(f.name)


def regtext(o, w):
    n = o[1]
    if len(o) > 2 and o[2]: return ["ah", "ch", "dh", "bh"][n]
    if w == 64: return R64[n]
    if n >= 8: return R64[n] + {32: "d", 16: "w", 8: "b"}[w]
    two = R64[n][1:]
    return {32: "e" + two, 16: two, 8: two[0] + "l" if n < 4 else two + "l"}[w]


def text(f, ops):
    """notes/TEXT-FORM.md"""
    def show(o, w):
        if o[0] == "r": return regtext(o, w)
        if o[0] == "i": return hex(o[1] % 2 ** w)
        if o[0] == "cl": return "cl"
        if o[0] == "one": return "0x1"
        if o[0] == "rel": return f"rel={o[1]}"
        _, base, index, scale, disp = o
        front = "" if base is None else base if base == "rip" else R64[base]
        if index is not None: front += ("+" if front else "") + f"{R64[index]}*{scale}"
        return f"[{front}{disp if not front else '' if disp == 0 else f'{disp:+d}'}]"
    op, w = f.op, f.w
    if op in ("ret", "syscall"): return op
    if op == "j": return f"j{CCTEXT[f.cc]} {show(ops[0], 64)}"
    if op in ("call", "jmp", "prefetcht0"): return f"{op} {show(ops[0], 64)}"
    if op == "set": return f"set{CCTEXT[f.cc]}.8 {show(ops[0], 8)}"
    if op == "xchg" and ops[1][0] == "r": ops = sorted(ops, key=lambda o: -o[1])
    name = {"cmov": "cmov" + CCTEXT[getattr(f, "cc", 0)], "movabs": "mov"}.get(op, op) + f".{w}" + (f".{f.sw}" if f.sw else "")
    shift = op in ("shl", "shr", "sar")
    parts = [show(o, 8 if shift and o[0] == "i" else f.sw if f.sw and i == 0 else w) for i, o in enumerate(ops)]
    if op == "imul" and len(ops) == 3: return f"{name} {parts[2]}, {parts[1]}, {parts[0]}"
    return f"{name} {', '.join(reversed(parts))}"


# ---- States ------------------------------------------------------------------------------------------------------------

def edges(w):
    s = {0, 1, 2, 3, 0x7F, 0x80, 0xFF, 2 ** (w - 1) - 1, 2 ** (w - 1), 2 ** (w - 1) + 1, 2 ** w - 1, 2 ** w - 2, 2 ** (w // 2),
         2 ** (w // 2) - 1, 0x5555555555555555 % 2 ** w, 0x0F, 0x10}
    return sorted(x for x in s if x < 2 ** w)


FEW = {w: sorted({0, 1, 0x0F, 2 ** (w - 1) - 1, 2 ** (w - 1), 2 ** w - 1, 0x80}) for w in (8, 16, 32, 64)}


def value(rng, w=64):
    k = rng.random()
    return rng.choice(edges(w)) if k < 0.35 else rng.getrandbits(rng.randrange(1, w + 1)) if k < 0.6 else rng.getrandbits(w)


GOOD = [0x10000, 0x20000, 0x7F1234567000, TOP - 3 * 4096]


class State:
    def __init__(self, f, rng):
        self.f, self.rng = f, rng
        self.regs = [value(rng) for _ in range(16)]
        self.rip, self.flags, self.pages, self.data, self.ops, self.wide = 0x401000, rng.randrange(64), {}, {}, None, False
        self.free = None

    def map(self, a, perm="rw-"):
        self.pages.setdefault(a % 2**64 // 4096, (perm, self.rng.randrange(256)))

    def put(self, a, n, v):
        for i, b in enumerate(le(v, n)):
            self.data[(a + i) % 2**64] = b

    def set(self, o, w, v):
        """The operand's value. The other bits of a register stay."""
        if o[0] == "r":
            s = 8 if len(o) > 2 and o[2] else 0
            m = (2 ** w - 1) << s
            self.regs[o[1]] = self.regs[o[1]] & ~m & M64 | (v << s) & m
        elif o[0] == "m":
            self.put(self.ea, w // 8, v)

    def imm(self, v=None):
        """A constant that the encoding can hold."""
        f, rng = self.f, self.rng
        bits = 64 if f.op == "movabs" else 8 if f.op in ("shl", "shr", "sar", "push") else min(f.w, 32)
        if v is None:
            v = rng.choice([value(rng, bits), value(rng, 8)])
        v %= 2 ** bits
        return ("i", v - 2 ** bits if v >> (bits - 1) else v)

    def address(self, ea, mode=None):
        """An operand with this address, by a random kind of address unless told. Sets the registers it uses."""
        rng, small = self.rng, rng_disp(self.rng)
        absolute = ea < 2**31 or ea >= 2**64 - 2**31
        mode = mode or rng.choice(["base", "disp", "index", "index", "scaled"] + ["absolute"] * absolute)
        self.ea = ea
        if mode == "rip":
            return ("m", "rip", None, 1, None)      # the distance is filled in when the length is known
        if mode == "absolute":
            return ("m", None, None, 1, ea - 2**64 if ea >= 2**63 else ea)
        base, index = rng.sample(self.free, 2)
        if mode in ("base", "disp", "rsp"):
            base = RSP if mode == "rsp" else base
            disp = 0 if mode == "base" else small
            self.regs[base] = (ea - disp) % 2**64
            return ("m", base, None, 1, disp)
        scale = rng.choice([1, 2, 4, 8])
        if mode == "scaled":
            disp = ea % scale + rng.choice([0, -8, 8, 64, -128, 4096])
            self.regs[index] = (ea - disp) % 2**64 // scale + rng.choice([0, 0, 2**64 // scale * rng.randrange(scale)])
            return ("m", None, index, scale, disp)
        i = rng.choice([rng.randrange(4096), value(rng)])
        self.regs[index], self.regs[base] = i, (ea - i * scale - small) % 2**64
        return ("m", base, index, scale, small)

    def operands(self, ea=None, mode=None, imm=None, count=None, avoid=(), high=False, regs=None):
        """Fill in the operands: registers that nothing else uses, a constant, an address."""
        f, rng = self.f, self.rng
        pool = [r for r in range(16) if r != RSP and r not in f.implicit and r not in avoid]
        rng.shuffle(pool)
        regs, ops = list(regs or []), []
        for k in f.kinds:
            if k == "r":
                n = regs.pop(0) if regs else pool.pop()
                if n in pool: pool.remove(n)
                ops.append(("r", n, True) if high and n < 4 else ("r", n))
            else:
                ops.append(k)
        self.free = pool
        for i, k in enumerate(ops):
            if k == "m":
                if ea is None:
                    ea = rng.choice(GOOD) + rng.randrange(0, 4096 - 8)
                    self.map(ea)
                ops[i] = self.address(ea, mode)
                for j in range(-8, 16): self.data.setdefault((ea + j) % 2**64, rng.randrange(256))
            elif k == "i": ops[i] = self.imm(count if count is not None else imm)
            elif k in ("cl", "one"): ops[i] = (k,)
            elif k == "rel": ops[i] = ("rel", rng.choice([0, 1, -2, 5, 127, -128, 128, -129, 0x1000, -0x1000]))
        self.ops = ops
        if f.stack and RSP not in (regs or []):
            self.stack_at(0x600000 + 0x800 + 8 * rng.randrange(-32, 32))
        return self

    def stack_at(self, rsp, perm="rw-"):
        """Set rsp, and map the slot that the instruction uses."""
        self.regs[RSP] = rsp % 2**64
        a = rsp - 8 if self.f.stack == "w" else rsp
        self.map(a, perm); self.map(a + 7, perm)
        for i in range(-16, 24): self.data.setdefault((rsp + i) % 2**64, self.rng.randrange(256))
        if self.f.op == "ret": self.put(rsp, 8, self.rng.choice([0x401234, 0x10000, TOP - 1, 0]))
        return self

    def get(self, o):
        """The value of an operand of the operation's width."""
        n = self.f.w // 8
        if o[0] == "r": return self.regs[o[1]] >> (8 if len(o) > 2 and o[2] else 0) & 2 ** self.f.w - 1
        _, base, index, scale, disp = o
        a = self.ea if base == "rip" else (self.regs[base] if base is not None else 0) + (self.regs[index] * scale if index is not None else 0) + disp
        byte = lambda x: self.data.get(x, self.pages.get(x // 4096, ("", 0))[1])
        return sum(byte((a + i) % 2**64) << 8 * i for i in range(n))

    def stratum(self, name):
        """A state of `main` in which `bsr` meets zero or a division faults belongs to its own stratum (RULES.md, section 6)."""
        if name == "main" and self.f.op == "bsr" and self.get(self.ops[0]) == 0: return "bsr-zero"
        if name == "main" and self.f.op == "div" and self.regs[RDX] % 2 ** self.f.w >= self.get(self.ops[0]): return "divide"
        return name

    def json(self):
        f, ops = self.f, list(self.ops)
        for i, o in enumerate(ops):
            if o[0] == "m" and o[1] == "rip" and o[4] is None:
                n = len(encode(f, ops[:i] + [("m", "rip", None, 1, 0)] + ops[i + 1:], self.wide))
                d = (self.ea - self.rip - n + 2**63) % 2**64 - 2**63
                assert fits(d, 32), (f.name, hex(self.ea), hex(self.rip))
                ops[i] = ("m", "rip", None, 1, d)
        over = {}
        for a in sorted(self.data):
            if a // 4096 in self.pages: over.setdefault(a // 4096, []).append([hex(a), self.data[a]])
        state = {"regs": {r: hex(v) for r, v in zip(R64, self.regs)}, "rip": hex(self.rip), "flags": self.flags,
                 "mem": [{"base": hex(p * 4096), "perm": perm, "fill": fill, "over": over.get(p, [])}
                         for p, (perm, fill) in sorted(self.pages.items())]}
        return {"bytes": encode(f, ops, self.wide).hex(), "text": text(f, ops), "state": state}


def rng_disp(rng):
    return rng.choice([0, 8, -8, 1, 127, -128, 128, -129, 4096, 2**31 - 1, -2**31, rng.randrange(-2**31, 2**31)])


# ---- The classes. Each yields (stratum, State). ----------------------------------------------------------------------

CLASSES = {}


def corner(applies):
    def add(g):
        CLASSES[g.__name__.replace("_", "-")] = (applies, g)
        return g
    return add


SHIFT = lambda f: f.op in ("shl", "shr", "sar")
regdst = lambda f: f.kinds and f.kinds[-1] == "r" and f.op not in ("push", "cmp", "test", "mul", "div")
arith = lambda f: f.op in BINARY + ["test", "inc", "dec", "neg", "not"]


@corner(SHIFT)
def shift_count(f, rng, count):
    """Every count from 0 to 255 in cl, all corner counts as a constant; edge values; the destination may be rcx."""
    some = [0, 1, 2, 7, 8, 9, 15, 16, 17, 24, 30, 31, 32, 33, 47, 48, 62, 63, 64, 65, 95, 96, 97, 127, 128, 129, 160, 191, 192, 224, 254, 255]
    counts = [1] if "one" in f.kinds else range(256) if "cl" in f.kinds and "m" not in f.kinds else some
    values = [1, 2 ** (f.w - 1), 2 ** f.w - 1, 2 ** (f.w - 1) - 1, 2 ** (f.w - 2), None]
    for c in counts:
        for v in values if c not in (0, 1, 31, 32, 33, 63, 64) and len(counts) > 1 else values + edges(f.w):
            s = State(f, rng).operands(count=c)
            s.set(s.ops[1], f.w, value(rng, f.w) if v is None else v)
            if "cl" in f.kinds: s.regs[RCX] = s.regs[RCX] & ~255 | c
            yield "main", s
        if "cl" in f.kinds and "m" not in f.kinds:
            s = State(f, rng).operands()
            s.ops[1] = ("r", RCX)
            s.regs[RCX] = s.regs[RCX] & ~255 | c
            yield "main", s


@corner(arith)
def flags_arith(f, rng, count):
    """All pairs of edge values, with the carry in clear and set."""
    unary = len(f.kinds) == 1
    for a, b, c in itertools.product(edges(f.w), [0] if unary else FEW[f.w] if "m" in f.kinds or "i" in f.kinds else edges(f.w), (0, 1)):
        s = State(f, rng).operands(imm=b)
        s.set(s.ops[-1], f.w, a)
        if not unary: s.set(s.ops[0], f.w, b)
        s.flags = s.flags & ~1 | c
        yield "main", s


@corner(lambda f: f.op in ("mul", "imul"))
def product(f, rng, count):
    """Products around the end of the low half, of either sign; the operand may be rax or rdx."""
    w = f.w
    pairs = list(itertools.product(edges(w), edges(w)))
    for _ in range(100):
        a = rng.randrange(1, 2 ** w)
        for limit in (2 ** (w - 1), 2 ** w): pairs += [(a, (limit // a + d) % 2 ** w) for d in (0, 1)]
    for a, b in pairs:
        s = State(f, rng).operands(imm=b)
        s.set(s.ops[-1] if f.op == "imul" and len(s.ops) == 2 else ("r", RAX) if f.op == "mul" else s.ops[1], w, a)
        if f.kinds[0] != "i": s.set(s.ops[0], w, b)
        yield "main", s
    if f.kinds == ["r"]:
        for r in (RAX, RDX):
            for _ in range(20): yield "main", State(f, rng).operands(regs=[r])


def division(f, rng, hi, lo, b):
    s = State(f, rng).operands()
    s.set(("r", RAX), f.w, lo); s.set(("r", RDX), f.w, hi); s.set(s.ops[0], f.w, b)
    return s


@corner(lambda f: f.op == "div")
def divide_zero(f, rng, count):
    """R. The divisor is zero."""
    for a, b in itertools.product(edges(f.w), FEW[f.w]): yield "divide", division(f, rng, a, b, 0)
    for _ in range(count): yield "divide", division(f, rng, value(rng, f.w), value(rng, f.w), 0)
    if f.kinds == ["r"]:
        for r in (RAX, RDX):
            s = State(f, rng).operands(regs=[r]); s.set(("r", r), f.w, 0)
            yield "divide", s


@corner(lambda f: f.op == "div")
def divide_overflow(f, rng, count):
    """R. The quotient is one too large (upper half equal to the divisor), or far too large."""
    top = 2 ** f.w
    for b, lo in itertools.product([x for x in edges(f.w) if x], FEW[f.w]):
        for hi in {b, top - 1, min(b + 1, top - 1)}: yield "divide", division(f, rng, hi, lo, b)
    for _ in range(count):
        b = max(1, value(rng, f.w))
        yield "divide", division(f, rng, rng.choice([b, rng.randrange(b, top)]), value(rng, f.w), b)
    if f.kinds == ["r"]:
        for lo in FEW[f.w]:
            s = State(f, rng).operands(regs=[RDX]); s.set(("r", RAX), f.w, lo); s.set(("r", RDX), f.w, value(rng, f.w) | 1)
            yield "divide", s


@corner(lambda f: f.op == "div")
def divide_fits(f, rng, count):
    """R. The largest quotient that fits, the largest remainder, and random ones."""
    top = 2 ** f.w
    for b in [x for x in edges(f.w) if x]:
        for q, r in {(top - 1, b - 1), (top - 1, 0), (0, b - 1), (1, 0), (top // 2, b // 2)}:
            a = q * b + r
            yield "main", division(f, rng, a // top, a % top, b)
    for _ in range(count):
        b = max(1, value(rng, f.w)); a = value(rng, f.w) * b + rng.randrange(b)
        yield "main", division(f, rng, a // top, a % top, b)
    if f.kinds == ["r"]:
        for hi in (0, 1, 5):
            s = State(f, rng).operands(regs=[RAX]); s.set(("r", RAX), f.w, 2 ** (f.w - 1) + 7); s.set(("r", RDX), f.w, hi)
            yield "main", s


def scan(f, rng, x, same=False, upper=None):
    s = State(f, rng).operands(regs=[RDI, RDI] if same else None)
    if upper is not None: s.regs[s.ops[1][1]] = s.regs[s.ops[1][1]] % 2**32 | upper << 32
    s.set(s.ops[0], f.w, x)
    return s


@corner(lambda f: f.op == "bsr")
def bsr_zero(f, rng, count):
    """R. The source is zero; the upper half of the destination is zero or not; one register for both."""
    for flags, upper in itertools.product(range(64), (0, 1, 2**32 - 1)):
        s = scan(f, rng, 0, upper=upper); s.flags = flags
        yield "bsr-zero", s
    for i in range(count): yield "bsr-zero", scan(f, rng, 0, same=i % 8 == 0 and f.kinds[0] == "r")


@corner(lambda f: f.op == "bsr")
def bsr_nonzero(f, rng, count):
    """Every position of the highest bit."""
    for k in range(f.w):
        for low in (0, 2 ** k - 1, rng.getrandbits(k) if k else 0): yield "main", scan(f, rng, 2 ** k + low, same=low == 0 and f.kinds[0] == "r")


@corner(lambda f: f.op == "bswap")
def bswap(f, rng, count):
    """Each byte alone, edges, flags kept, upper half cleared. All 16 registers."""
    for v in [0xFF << 8 * i for i in range(f.w // 8)] + edges(f.w) + [0x0123456789ABCDEF % 2 ** f.w]:
        s = State(f, rng).operands(); s.set(s.ops[0], f.w, v)
        yield "main", s
    for r in range(16): yield "main", State(f, rng).operands(regs=[r])


@corner(lambda f: regdst(f) and f.w == 32)
def upper_half(f, rng, count):
    """32-bit results in a register whose upper half is all ones; for cmov both truth values; one register for both."""
    for i in range(64 if f.op == "cmov" else 16):
        same = i % 4 == 3 and f.kinds.count("r") == 2
        s = State(f, rng).operands(regs=[RBX] * 2 if same else None)
        s.regs[s.ops[-1][1]] |= 0xFFFFFFFF << 32
        if f.op == "cmov": s.flags = i
        yield "main", s


@corner(lambda f: regdst(f) and f.w in (8, 16))
def narrow_write(f, rng, count):
    """8-bit and 16-bit results keep the other bits, in ah, ch, dh and bh too."""
    for r in range(16):
        for high in ((False, True) if r < 4 and f.w == 8 and "m" not in f.kinds else (False,)):
            for fill in (0, M64, 0x1122334455667788):
                if f.kinds.count("r") == 2: regs = [(r + 1) % 4, r] if high else [(r + 5) % 16, r]
                else: regs = [r]
                if r in f.implicit: continue
                s = State(f, rng).operands(regs=regs, high=high)
                s.regs[r] = fill
                yield "main", s


@corner(lambda f: f.kinds.count("r") and (f.w == 8 or f.sw == 8) and "m" not in f.kinds and f.op != "set")
def high_byte(f, rng, count):
    """ah, ch, dh, bh as source, destination and both, also two halves of one register."""
    two = f.kinds.count("r") == 2 and f.op != "movzx"
    for a, b in itertools.product(range(4), range(4) if two else [0]):
        for ha, hb in itertools.product((False, True), (False, True) if two else (False,)):
            s = State(f, rng).operands()
            s.ops = [("r", a, True) if ha else ("r", a), ("r", b, True) if hb else ("r", b)] if two else \
                [("r", a, ha and f.w < 64), ("r", b)] if f.op == "movzx" else [s.ops[0], ("r", a, ha)] if len(s.ops) == 2 else [("r", a, ha)]
            yield "main", s


@corner(lambda f: f.op in ("set", "cmov", "j"))
def condition(f, rng, count):
    """All 64 values of the flags."""
    for flags, _ in itertools.product(range(64), range(2)):
        s = State(f, rng).operands(); s.flags, s.wide = flags, rng.random() < 0.5
        yield "main", s


@corner(lambda f: "i" in f.kinds and not SHIFT(f))
def immediate(f, rng, count):
    """Constants whose sign extension matters, in both encodings."""
    bits = 64 if f.op == "movabs" else 8 if f.op == "push" else min(32, f.w)
    for v in edges(bits) + [2 ** bits - 128, 2 ** bits - 129, 0x80 % 2 ** bits, 0x81]:
        for wide in (False, True):
            s = State(f, rng).operands(imm=v); s.wide = wide and f.op != "push"
            yield "main", s


@corner(lambda f: f.kinds.count("r") >= 1)
def same_register(f, rng, count):
    """One register in every place, all 16 registers. For push and pop: rsp itself."""
    for r in range(16):
        if f.kinds.count("r") == 1 and not f.stack and r not in (RSP, RAX, RDX, RCX): continue
        s = State(f, rng).operands(regs=[r, r][:f.kinds.count("r")])
        if f.stack: s.stack_at(0x600800 + rng.randrange(-64, 64))
        yield "main", s


@corner(lambda f: f.stack)
def stack(f, rng, count):
    """Every alignment of rsp, a slot on two pages, return addresses at the edges."""
    for off in [0x800 + d for d in range(-8, 9)] + [4096 + d for d in range(-8, 9)] + [d for d in range(0, 9)]:
        s = State(f, rng).operands(); s.stack_at(0x600000 + off)
        yield "main", s
    if f.op == "ret":
        for t in (0, 1, 0x401000, TOP - 1, 2**64 - 1, 0xFFFF800000000000):
            s = State(f, rng).operands(); s.put(s.regs[RSP], 8, t)
            yield "main" if t < TOP else "noncanonical", s


@corner(lambda f: f.mem or f.op in ("lea", "prefetcht0"))
def rsp_operand(f, rng, count):
    """The memory operand is addressed by rsp. For push it overlaps the slot that is written, wholly or in part."""
    for d in ([-16, -12, -9, -8, -7, -4, -1, 0, 1, 4, 7, 8, 16] if f.stack else [-8, 0, 1, 8, 127, -128, 128]):
        s = State(f, rng); rsp = 0x600800 + rng.randrange(-64, 64)
        s.operands(ea=rsp + d, mode="rsp"); s.map(rsp)
        i = f.kinds.index("m"); s.ops[i] = ("m", RSP, None, 1, d)
        s.regs[RSP] = rsp
        yield "main", s


@corner(lambda f: "m" in f.kinds)
def address_register(f, rng, count):
    """A register of the address is also the source or the destination, or is base and index at once."""
    i = f.kinds.index("m")
    for scale, disp in itertools.product((1, 2, 4, 8), (0, 8, -128, 2**31 - 1)):
        s = State(f, rng).operands(); a = s.free[0]
        ea = ((0x20000 + 8 * rng.randrange(64)) * (scale + 1) + disp)
        s.pages.clear() if not f.stack else None
        s.map(ea); s.map(ea + 7); s.regs[a] = (ea - disp) // (scale + 1); s.ops[i] = ("m", a, a, scale, disp)
        yield "main", s
        others = [k for k, o in enumerate(s.ops) if o[0] == "r"]
        for which in ("base", "index") if others else ():
            s = State(f, rng).operands(); r, a = s.ops[others[0]][1], s.free[0]
            if r in (RSP,): continue
            ea = 0x30000 + 8 * rng.randrange(256)
            s.map(ea)
            if which == "base": s.regs[r] = (ea - disp) % 2**64; s.ops[i] = ("m", r, None, 1, disp)
            else: s.regs[r] = 3; s.regs[a] = (ea - disp - 3 * scale) % 2**64; s.ops[i] = ("m", a, r, scale, disp)
            yield "main", s


@corner(lambda f: "m" in f.kinds)
def address_wrap(f, rng, count):
    """The sum of base, index and displacement passes 2^64, or a scaled index alone does; the address itself is ordinary."""
    for k in range(24):
        s = State(f, rng).operands(); ea = s.ea
        i, (b, x) = f.kinds.index("m"), s.free[:2]
        scale, disp = rng.choice([1, 2, 4, 8]), rng.choice([0, 127, -128, 2**31 - 1, -2**31])
        s.regs[x] = [2**64 - 1, 2**63, 2**61 + 1, 2**64 - 8, 2**63 - 1, rng.getrandbits(64)][k % 6]
        s.regs[b] = (ea - s.regs[x] * scale - disp) % 2**64; s.ops[i] = ("m", b, x, scale, disp)
        yield "main", s


@corner(lambda f: "m" in f.kinds)
def address_mode(f, rng, count):
    """Every base and every index register, with the encodings that need a SIB byte or a displacement."""
    for r in range(16):
        for mode in ("base", "index"):
            if mode == "index" and r == RSP: continue
            s = State(f, rng).operands(avoid=[r]); i, a = f.kinds.index("m"), s.free[0]
            if f.stack and r == RSP: continue
            s.wide = rng.random() < 0.3; ea = s.ea
            if mode == "base": s.regs[r] = ea; s.ops[i] = ("m", r, None, 1, 0)
            else: s.regs[r] = 5; s.regs[a] = ea - 5 * 4 - 8; s.ops[i] = ("m", a, r, 4, 8)
            yield "main", s


def placed(f, rng, which, addr, pages, mode=None):
    """`which` access starts at `addr`; only `pages` {number: rights} are mapped there. Another access has a good page."""
    s = State(f, rng)
    if which == "operand": s.operands(ea=addr, mode=mode)
    else:
        s.operands()
        s.pages = {p: v for p, v in s.pages.items() if p != 0x600}
        s.regs[RSP] = (addr + 8) % 2**64 if f.stack == "w" else addr
        for i in range(-16, 24): s.data.setdefault((addr + i) % 2**64, rng.randrange(256))
        if f.op == "ret": s.put(addr, 8, 0x401234)
    for p, perm in pages.items(): s.map(p * 4096, perm)
    return s


accessing = lambda f: bool(f.accesses())


@corner(accessing)
def page_crossing(f, rng, count):
    """The access lies on two mapped pages, or on two cache lines, at every split."""
    for which, kind, n in f.accesses():
        for k in range(1, n):
            a = 0x30000 + 4096 - k
            yield "main", placed(f, rng, which, a, {a // 4096: "rw-", a // 4096 + 1: "rw-"})
            yield "main", placed(f, rng, which, 0x30000 + 128 - k, {0x30: "rw-"})
        for a in (0x30000, 0x31000 - n): yield "main", placed(f, rng, which, a, {0x30: "rw-"})


@corner(accessing)
def shape(f, rng, count):
    """As page-crossing, a few cases, with every way to cut up the access left open."""
    for which, kind, n in f.accesses():
        for a in {0x30000 + 8 * rng.randrange(8), 0x30000 + 64 * 3 + 1, 0x30000 + 128 - max(1, n // 2), 0x31000 - max(1, n // 2)}:
            yield "shape", placed(f, rng, which, a, {0x30: "rw-", 0x31: "rw-"})


@corner(accessing)
def unmapped(f, rng, count):
    """No page; only the first; only the second. Edges of the lower half and address zero."""
    for which, kind, n in f.accesses():
        for flags in ((0, 63, 1, 8, 9, 62) if f.op == "cmov" else (None,) * 3):
            for a, pages in [(0x30010, {}), (0x31000 - max(1, n - 1), {0x30: "rw-"}), (0x31000 - 1, {0x31: "rw-"} if n > 1 else {}), (0, {}), (TOP - 8, {})]:
                s = placed(f, rng, which, a, pages)
                if flags is not None: s.flags = flags
                yield "unmapped", s


@corner(accessing)
def unmapped_partial(f, rng, count):
    """A write or an update that runs from a mapped page into an unmapped one, at every split. Shapes left open for small ones."""
    for which, kind, n in f.accesses():
        for k in range(1, n):
            yield "unmapped", placed(f, rng, which, 0x31000 - k, {0x30: "rw-"})
            yield "unmapped", placed(f, rng, which, 0x31000 - k, {0x31: "rw-"})
        if n <= 4 and kind == "w": yield "shape", placed(f, rng, which, 0x31000 - 1, {0x30: "rw-"})


@corner(lambda f: f.op == "div" and f.mem)
def two_faults(f, rng, count):
    """The divisor's page is missing, and the upper half of the dividend is large or zero."""
    for hi in (0, 5):
        s = placed(f, rng, "operand", 0x30010, {}); s.set(("r", RDX), f.w, hi)
        yield "unmapped", s


@corner(accessing)
def read_only(f, rng, count):
    """Pages without the right to write: the whole operand, its first part, its second part. Reads must not mind."""
    for which, kind, n in f.accesses():
        for a, pages in [(0x30010, {0x30: "r--"}), (0x30010, {0x30: "r-x"}), (0x31000 - max(1, n // 2), {0x30: "rw-", 0x31: "r--"}),
                         (0x31000 - max(1, n // 2), {0x30: "r--", 0x31: "rw-"})]:
            touched = {a // 4096, (a + n - 1) // 4096}
            bad = kind != "r" and any(pages.get(p, "r").count("w") == 0 for p in touched)
            for _ in range(3): yield "rights" if bad else "main", placed(f, rng, which, a, pages)
    if f.op in BINARY + ["mov"] and f.mem == "u" and f.kinds[0] == "i":
        s = State(f, rng).operands(ea=0x30010, imm=0); s.map(0x30010, "r--")
        yield "rights", s


HOLE = [TOP, TOP + 0x100, 2**48, 2**63, 0xFFFF7FFFFFFFF000, 0x1234567890ABC000]


@corner(accessing)
def non_canonical(f, rng, count):
    """An address outside the canonical halves, on a page that is mapped and on one that is not; accesses into the gap."""
    for which, kind, n in f.accesses():
        for a, there in itertools.product(HOLE, (True, False)):
            yield "noncanonical", placed(f, rng, which, a, {a // 4096: "rw-"} if there else {})
        for k in range(1, n):
            for low, high in ((TOP, "both"), (TOP, "first"), (0xFFFF800000000000, "both")):
                a = low - k
                pages = {a // 4096: "rw-", a // 4096 + 1: "rw-"} if high == "both" else {a // 4096: "rw-"}
                yield "noncanonical", placed(f, rng, which, a, pages)


@corner(accessing)
def wrap_2_64(f, rng, count):
    """The operand runs past the last address to address zero, both pages mapped or one; and the upper canonical half."""
    last = 2**52 - 1
    for which, kind, n in f.accesses():
        for k in range(1, n):
            for pages in ({last: "rw-", 0: "rw-"}, {last: "rw-"}, {0: "rw-"}): yield "noncanonical", placed(f, rng, which, 2**64 - k, pages)
        for a in (0xFFFF800000000000, 2**64 - n): yield "noncanonical", placed(f, rng, which, a, {a // 4096: "rw-"})
        yield "noncanonical", placed(f, rng, which, 0, {0: "rw-"})


@corner(lambda f: f.op in ("j", "jmp", "call"))
def jump_target(f, rng, count):
    """Forward, back, to itself and to the next instruction; from the end of the lower half into the gap; below zero."""
    for d in (0, -2, -5, -6, 1, 127, -128, 128, -129, 2**31 - 1, -2**31):
        for flags in (0, 63, 1, 8, 16, 32):
            s = State(f, rng).operands(); s.rip, s.flags, s.ops, s.wide = 0x90000000, flags, [("rel", d)], rng.random() < 0.5
            yield "main", s
    for rip, d in ((TOP - 64, 100), (TOP - 64, 2**31 - 1), (TOP - 8, 0), (TOP - 6, 0), (TOP - 5, 0), (TOP - 2, 0), (0x1000, -0x2000), (0x1000, -2**31)):
        for flags in (0, 63, 1, 8, 16, 32):
            s = State(f, rng).operands(); s.rip, s.flags, s.ops, s.wide = rip, flags, [("rel", d)], True
            yield "noncanonical", s


@corner(lambda f: f.op == "ret")
def return_target(f, rng, count):
    """Return addresses outside the canonical halves."""
    for t in HOLE + [TOP - 1, 0xFFFF800000000000, M64]:
        s = State(f, rng).operands(); s.put(s.regs[RSP], 8, t)
        yield "noncanonical", s


@corner(lambda f: f.op == "call")
def call_faults(f, rng, count):
    """A bad target and a bad stack slot at once, or either alone."""
    for good_slot, rip in itertools.product((True, False), (0x401000, TOP - 64)):
        s = State(f, rng).operands(); s.rip, s.ops = rip, [("rel", 4096)]
        if not good_slot: s.pages.clear()
        yield "noncanonical" if rip != 0x401000 else "main" if good_slot else "unmapped", s


@corner(lambda f: "m" in f.kinds)
def rip_relative(f, rng, count):
    """R for the forms that the binary uses with rip, a few for the others. Also the instruction's own bytes as operand."""
    for k in range(count if f.name in ("cmpq m64,r64", "leaq m64,r64", "movq m64,r64") else 24):
        s = State(f, rng); s.wide = False
        s.rip = rng.choice([0x10000 + rng.randrange(4096), 0x401000 + rng.randrange(65536), 0x7F0000000000 + rng.randrange(2**30), TOP - 2**31 - 8192])
        far = rng.choice([4096, 65536, 2**20, 2**31 - 8192])
        ea = s.rip + 64 + rng.randrange(far) if k % 2 or s.rip < far + 0x10000 else s.rip - 16 - rng.randrange(far)
        if k % 16 == 5: ea = ea // 4096 * 4096 + 4096 - rng.randrange(1, 9)
        if ea > TOP - 4096 - 16 or ea < 0x10000: ea = s.rip + 64
        s.map(ea); s.map(ea + 7)
        yield "rip", s.operands(ea=ea, mode="rip")
    if f.mem == "r":
        for d in range(0, 8):
            s = State(f, rng); s.operands(ea=s.rip + d, mode="rip"); s.map(s.rip, "r-x"); s.put(s.rip, len(bytes.fromhex(s.json()["bytes"])), 0)
            s.put(s.rip, len(s.json()["bytes"]) // 2, int.from_bytes(bytes.fromhex(s.json()["bytes"]), "little"))
            yield "rip", s


@corner(lambda f: f.op == "prefetcht0")
def prefetch(f, rng, count):
    """A hint never faults: mapped, unmapped, read-only and non-canonical addresses."""
    for a, pages in [(0x30010, {0x30: "rw-"}), (0x30010, {0x30: "r--"}), (0x30010, {}), (0, {}), (0x31000 - 1, {0x30: "rw-"})] * 8:
        yield "unmapped" if not pages else "main", placed(f, rng, "operand", a, pages)
    for a in HOLE + [M64]: yield "noncanonical", placed(f, rng, "operand", a, {})


@corner(lambda f: f.op == "lea")
def lea_any(f, rng, count):
    """The address is only a number: any 64 bits, cut to 32 bits for leal."""
    for a in HOLE + edges(64) + [2**32 - 1, 2**32, 2**31]:
        for mode in ("base", "disp", "index", "scaled"): yield "main", State(f, rng).operands(ea=a, mode=mode)


@corner(lambda f: f.op == "xchg")
def exchange(f, rng, count):
    """Every pair of registers, or a memory operand: ordinary, on two lines, on two pages, not aligned."""
    if "m" in f.kinds:
        n = f.w // 8
        for a in (0x30000, 0x30001, 0x30000 + 64 - n // 2, 0x31000 - n // 2) * 4: yield "main", placed(f, rng, "operand", a, {0x30: "rw-", 0x31: "rw-"})
    else:
        for a, b in itertools.product(range(16), range(16)): yield "main", State(f, rng).operands(regs=[a, b])


@corner(lambda f: f.op != "j" and not f.mem and "rel" not in f.kinds and f.op != "ret")
def end_of_code(f, rng, count):
    """The instruction ends where the lower half ends, or at the last address, so the next one has no valid address."""
    for end in (TOP, 2**64):
        s = State(f, rng).operands(); s.rip = end - len(bytes.fromhex(s.json()["bytes"]))
        yield "noncanonical", s


def raw(rng, bs, note):
    """Bytes given as they are. Memory at rsi and rsp."""
    return {"bytes": bs, "text": None, "note": note, "state": {
        "regs": {r: hex(0x30100 if r == "rsi" else 0x30800 if r == "rsp" else rng.getrandbits(64)) for r in R64},
        "rip": "0x401000", "flags": rng.randrange(64), "mem": [{"base": "0x30000", "perm": "rw-", "fill": 1, "over": []}]}}


# Prefixes and second encodings: does one decoder take what the other refuses? None is in the binary.
RAW = [("f30f180e", "rep prefetcht0"), ("f20f180e", "repne prefetcht0"), ("660f180e", "66 prefetcht0"), ("480f180e", "REX.W prefetcht0"),
       ("f00f180e", "lock prefetcht0"), ("2e0f180e", "cs prefetcht0"), ("670f180e", "67 prefetcht0"), ("0f18c8", "prefetcht0 of a register"),
       ("f3c3", "rep ret"), ("f30fbdc6", "lzcnt"), ("f348 0fbdc6".replace(" ", ""), "lzcnt 64"), ("f390", "pause"), ("90", "nop"), ("4890", "xchg rax, rax by 90"),
       ("664889d8", "66 with REX.W"), ("486689d8", "REX before 66"), ("404889d8", "two REX"), ("c1f005", "shift group /6"), ("d1f0", "shift group /6 by one"),
       ("f6c801", "test by /1"), ("f7c801000000", "test by /1"), ("480fb6c4", "movzx rax, spl"), ("0fb6c4", "movzx eax, ah"),
       ("0f94c8", "sete with reg field 1"), ("0f94f8", "sete with reg field 7"), ("f0480106", "lock add"), ("f2e900000000", "bnd jmp"),
       ("66e900000000", "66 jmp"), ("66 7400".replace(" ", ""), "66 je"), ("6650", "push ax"), ("4850", "REX.W push"), ("4150", "push r8"), ("68ffffffff", "push imm32"),
       ("ff f0".replace(" ", ""), "push by FF /6"), ("8fc0", "pop by 8F /0"), ("8f06", "pop to memory"), ("63c0", "movsxd without REX.W"), ("660fc8", "bswap ax"),
       ("8dc0", "lea of a register"), ("0f0b", "ud2"), ("0f05", "syscall"), ("2e7400", "cs je"), ("3e7400", "ds je"), ("64488b06", "fs mov"),
       ("488b04 2500000300".replace(" ", ""), "absolute address"), ("678b06", "67 mov"), ("488b", "cut short"), ("", "no bytes"), ("c20800", "ret 8"), ("cb", "far ret"),
       ("66666666666666666666664889d8", "14 bytes"), ("6666666666666666666666666689d8", "15 bytes"), ("666666666666666666666666666689d8", "16 bytes")]


def generate(seed, count, classes):
    number = 0
    for name, (applies, make) in CLASSES.items():
        for f in ALL:
            if f.op == "syscall" or not applies(f): continue
            rng = random.Random(f"{seed}/{name}/{f.name}")
            for stratum, s in make(f, rng, count):
                if classes is None or name in classes:
                    yield dict(form=f.name, stratum=s.stratum(stratum), seed=seed, case=number, **{"class": name}, **s.json())
                number += 1
    rng = random.Random(f"{seed}/decoding")
    for b, note in RAW:
        if classes is None or "decoding" in classes:
            yield dict(form="extra bytes: " + note, stratum="main", seed=seed, case=number, **{"class": "decoding"}, **raw(rng, b, note))
        number += 1


ALL = forms()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--seed", type=int, default=20261229)
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--part", default="0/1")
    p.add_argument("--classes")
    p.add_argument("--list", action="store_true", help="the classes with what they do")
    p.add_argument("--out", default="-")
    a = p.parse_args()
    if a.list:
        for name, (applies, make) in CLASSES.items(): print(f"{name:18} {sum(bool(applies(f)) for f in ALL):4} forms  {make.__doc__}")
        return print(f"{'decoding':18} {len(RAW):4} byte strings  Prefixes and second encodings. None is in the binary.")
    classes = a.classes and a.classes.split(",")
    for c in classes or []:
        if c not in CLASSES and c != "decoding": sys.exit(f"no class {c}")
    i, n = map(int, a.part.split("/"))
    out = sys.stdout if a.out == "-" else gzip.GzipFile(a.out, "wb", mtime=0) if a.out.endswith(".gz") else open(a.out, "w")
    for c in generate(a.seed, a.count, classes):
        if c["case"] % n == i:
            line = json.dumps(c, separators=(",", ":")) + "\n"
            out.write(line.encode() if a.out.endswith(".gz") else line)
    if out is not sys.stdout: out.close()


if __name__ == "__main__":
    main()
