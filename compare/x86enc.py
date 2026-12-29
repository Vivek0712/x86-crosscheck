"""The encodings of the instruction forms in notes/FORMS.tsv: which rows of the opcode map make a form, and where the
parts of an instruction lie. Used by gen_sweep.py and decode_all.py.

`parse` reads the bytes of one instruction and names its form as objdump would. It is a third reading of the bytes,
written for this folder and used only to choose cases and to count them. No comparison trusts it: what an instruction
means is said by the two models alone.
"""
import pathlib, struct

W = pathlib.Path(__file__).resolve().parent.parent
REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
ALU = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"]
CC = ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"]
SHIFTS = {4: "shl", 5: "shr", 7: "sar"}
SUFFIX = {8: "b", 16: "w", 32: "l", 64: "q"}
M64 = 2**64 - 1


def signed(b):
    return int.from_bytes(b, "little", signed=True)


class Ins:
    """form: name and operand kinds. width: of the operation. src_width: of a widened source.
    enc: "r/m,r" and so on, which row was used. reg, rm: register numbers, rm None for memory.
    base, index: numbers or None. scale. disp. rip: operand counted from rip. imm: the immediate, signed. rel: distance."""
    __slots__ = ("bytes", "form", "width", "src_width", "op", "reg", "rm", "mem", "base", "index", "scale", "disp", "rip",
                 "imm", "rel", "rex", "mod", "at")

    def ea(self, regs, rip):
        """The address of the memory operand."""
        a = self.disp + (rip + len(self.bytes) if self.rip else 0)
        if self.base is not None: a += regs[self.base]
        if self.index is not None: a += regs[self.index] * self.scale
        return a & M64


def parse(bs):
    """The instruction at the front of `bs`, or None if it is not in the table."""
    i = Ins()
    n = 0
    i.reg = i.rm = i.base = i.index = i.imm = i.rel = i.src_width = i.mod = None
    i.mem = i.rip = False
    i.scale, i.disp, i.at = 1, 0, {}
    try:
        p66 = bs[n] == 0x66
        n += p66
        i.rex = rex = bs[n] if 0x40 <= bs[n] < 0x50 else None
        if rex is not None: i.at["rex"] = n
        n += rex is not None
        w, r, x, b = [(rex or 0) >> k & 1 for k in (3, 2, 1, 0)]
        op = bs[n]; i.at["op"] = n; n += 1
        if op == 0x0F: op = 0x0F00 | bs[n]; i.at["op"] = n; n += 1
        v = 64 if w else 16 if p66 else 32

        def modrm():
            nonlocal n
            i.at["modrm"] = n
            m = bs[n]; n += 1
            i.mod, g, rm = m >> 6, (m >> 3 & 7), m & 7
            i.reg = g + 8 * r
            if i.mod == 3: i.rm = rm + 8 * b; return g
            i.mem, size = True, [0, 1, 4][i.mod]
            if rm == 4:
                s = bs[n]; i.at["sib"] = n; n += 1
                ix = (s >> 3 & 7) + 8 * x
                i.index, i.scale = (None, 1) if ix == 4 else (ix, 1 << (s >> 6))
                if s & 7 == 5 and i.mod == 0: size = 4
                else: i.base = (s & 7) + 8 * b
            elif rm == 5 and i.mod == 0: i.rip, size = True, 4
            else: i.base = rm + 8 * b
            if size: i.at["disp"] = n
            i.disp = signed(bs[n:n + size]) if size else 0
            if n + size > len(bs): raise IndexError
            n += size
            return g

        def imm(size):
            nonlocal n
            if n + size > len(bs): raise IndexError
            i.at["imm"] = n
            n += size
            return signed(bs[n - size:n])

        E = lambda bits: ("m%d" if i.mem else "r%d") % bits
        G = lambda bits: "r%d" % bits
        z = 2 if v == 16 else 4
        s = SUFFIX[v]
        i.op, i.width = op, v
        if op < 0x40 and op & 7 < 6:
            k, low = ALU[op >> 3], op & 7
            if not low & 1: i.width = 8
            q = i.width
            if low < 4: modrm(); kinds = (G(q), E(q)) if low < 2 else (E(q), G(q))
            else: i.rm = 0; i.imm = imm(1 if q == 8 else z); kinds = ("imm", G(q))
            f = k + SUFFIX[q], ",".join(kinds)
        elif 0x50 <= op < 0x58: i.rm = op - 0x50 + 8 * b; i.width = 64; f = "pushq", "r64"
        elif 0x58 <= op < 0x60: i.rm = op - 0x58 + 8 * b; i.width = 64; f = "popq", "r64"
        elif 0x70 <= op < 0x80: i.rel = imm(1); f = "j" + CC[op - 0x70], "label"
        elif 0xB8 <= op < 0xC0:
            i.rm = op - 0xB8 + 8 * b
            i.imm = imm(v // 8); f = ("movabsq", "imm64,r64") if v == 64 else ("mov" + s, "imm," + G(v))
        elif op == 0x63 and w: modrm(); i.src_width = 32; f = "movslq", E(32) + ",r64"
        elif op in (0x69, 0x6B): modrm(); i.imm = imm(1 if op == 0x6B else z); f = "imul" + s, f"imm,{E(v)},{G(v)}"
        elif op == 0x6A: i.imm = imm(1); i.width = 64; f = "pushq", "imm"
        elif op in (0x80, 0x81, 0x83):
            if op == 0x80: i.width = 8
            k = modrm(); i.imm = imm(z if op == 0x81 else 1); f = ALU[k] + SUFFIX[i.width], "imm," + E(i.width)
        elif op in (0x84, 0x85):
            if op == 0x84: i.width = 8
            modrm(); f = "test" + SUFFIX[i.width], G(i.width) + "," + E(i.width)
        elif op == 0x87: modrm(); f = "xchg" + s, G(v) + "," + E(v)
        elif 0x88 <= op < 0x8C:
            if not op & 1: i.width = 8
            q = i.width; modrm(); f = "mov" + SUFFIX[q], ",".join((G(q), E(q)) if op < 0x8A else (E(q), G(q)))
        elif op == 0x8D: modrm(); f = ("lea" + s, f"m{v},{G(v)}") if i.mem else None
        elif op in (0xA8, 0xA9):
            if op == 0xA8: i.width = 8
            i.rm = 0; i.imm = imm(1 if op == 0xA8 else z); f = "test" + SUFFIX[i.width], "imm," + G(i.width)
        elif op in (0xC1, 0xD1, 0xD3):
            k = SHIFTS.get(modrm())
            if op == 0xC1: i.imm = imm(1)
            f = k and (k + s, {0xC1: "imm,", 0xD1: "", 0xD3: "cl,"}[op] + E(v))
        elif op == 0xC3: i.width = 64; f = "retq", "-"
        elif op in (0xC6, 0xC7):
            if op == 0xC6: i.width = 8
            k = modrm(); i.imm = imm(1 if op == 0xC6 else z); f = ("mov" + SUFFIX[i.width], "imm," + E(i.width)) if k == 0 else None
        elif op in (0xE8, 0xE9, 0xEB):
            i.rel = imm(1 if op == 0xEB else 4); f = "callq" if op == 0xE8 else "jmp", "label"
        elif op in (0xF6, 0xF7):
            if op == 0xF6: i.width = 8
            k, q = modrm(), i.width
            if k == 0: i.imm = imm(1 if q == 8 else z)
            name = {0: "test", 2: "not", 3: "neg", 4: "mul", 6: "div"}.get(k)
            f = name and (name + SUFFIX[q], ("imm," if k == 0 else "") + E(q))
            if op == 0xF6 and k: f = None
        elif op == 0xFF:
            k = modrm()
            if k == 6: i.width = 64
            f = {0: ("inc" + s, E(v)), 1: ("dec" + s, E(v)), 6: ("pushq", E(64))}.get(k)
        elif 0x0F40 <= op < 0x0F50: modrm(); f = "cmov" + CC[op & 15] + s, E(v) + "," + G(v)
        elif 0x0F80 <= op < 0x0F90: i.rel = imm(4); f = "j" + CC[op & 15], "label"
        elif 0x0F90 <= op < 0x0FA0: i.width = 8; modrm(); f = "set" + CC[op & 15], E(8)
        elif 0x0FC8 <= op < 0x0FD0: i.rm = (op & 7) + 8 * b; f = "bswap" + s, G(v)
        elif op == 0x0F05: f = "syscall", "-"
        elif op == 0x0F18: f = ("prefetcht0", "m8") if modrm() == 1 and i.mem else None; i.width = 8
        elif op == 0x0FAF: modrm(); f = "imul" + s, E(v) + "," + G(v)
        elif op in (0x0FB6, 0x0FB7):
            modrm(); i.src_width = 8 if op == 0x0FB6 else 16
            f = "movz" + SUFFIX[i.src_width] + s, E(i.src_width) + "," + G(v)
        elif op == 0x0FBD: modrm(); f = "bsr" + s, E(v) + "," + G(v)
        else: f = None
    except IndexError:
        return None
    if not f or n > len(bs): return None
    i.form, i.bytes = f, bytes(bs[:n])
    return i


# ---------- the rows that make a form ----------

def rows(mn, kinds):
    """The rows of the opcode map that give the form: (opcode, /digit or None, immediate bytes, r/m operand).
    The r/m operand is "r", "m", "+r" (register in the opcode), "a" (always rax) or None."""
    ks = kinds.split(",")
    if mn in ("jmp", "callq"): return [(o, None, n, None) for o, n in ([(0xE8, 4)] if mn == "callq" else [(0xE9, 4), (0xEB, 1)])]
    if mn[0] == "j": c = CC.index(mn[1:]); return [(0x70 + c, None, 1, None), (0x0F80 + c, None, 4, None)]
    if mn == "retq": return [(0xC3, None, 0, None)]
    if mn == "syscall": return [(0x0F05, None, 0, None)]
    if mn.startswith("set"): return [(0x0F90 + CC.index(mn[3:]), "any", 0, "r")]
    if mn == "prefetcht0": return [(0x0F18, 1, 0, "m")]
    if mn == "movslq": return [(0x63, None, 0, ks[0][0])]
    if mn.startswith("movz"): return [(0x0FB6 if mn[4] == "b" else 0x0FB7, None, 0, ks[0][0])]
    if mn == "movabsq": return [(0xB8, None, 8, "+r")]
    name, bits = mn[:-1], {"b": 8, "w": 16, "l": 32, "q": 64}[mn[-1]]
    v, z = bits > 8, {8: 1, 16: 2}.get(bits, 4)
    if name.startswith("cmov"): return [(0x0F40 + CC.index(name[4:]), None, 0, ks[0][0])]
    if name in ALU:
        k = ALU.index(name)
        if ks[0] == "imm":
            m = ks[1][0]
            out = [(0x81 if v else 0x80, k, z, m)] + ([(0x83, k, 1, m)] if v else [])
            return out + ([(8 * k + 4 + v, None, z, "a")] if m == "r" else [])
        if ks[1][0] == "m": return [(8 * k + v, None, 0, "m")]
        if ks[0][0] == "m": return [(8 * k + 2 + v, None, 0, "m")]
        return [(8 * k + v, None, 0, "r"), (8 * k + 2 + v, None, 0, "r")]
    if name == "test":
        if ks[0] == "imm": return [(0xF6 + v, 0, z, ks[1][0])] + ([(0xA8 + v, None, z, "a")] if ks[1][0] == "r" else [])
        return [(0x84 + v, None, 0, ks[1][0])]
    if name == "mov":
        if ks[0] == "imm": return [(0xC6 + v, 0, z, ks[1][0])] + ([(0xB8, None, z, "+r")] if ks[1][0] == "r" and bits in (16, 32) else [])
        if ks[1][0] == "m": return [(0x88 + v, None, 0, "m")]
        if ks[0][0] == "m": return [(0x8A + v, None, 0, "m")]
        return [(0x88 + v, None, 0, "r"), (0x8A + v, None, 0, "r")]
    if name == "lea": return [(0x8D, None, 0, "m")]
    if name == "imul":
        if len(ks) == 3: return [(0x69, None, z, ks[1][0]), (0x6B, None, 1, ks[1][0])]
        return [(0x0FAF, None, 0, ks[0][0])]
    if name in ("inc", "dec"): return [(0xFF, 0 if name == "inc" else 1, 0, ks[0][0])]
    if name in ("not", "neg", "mul", "div"): return [(0xF7, {"not": 2, "neg": 3, "mul": 4, "div": 6}[name], 0, ks[0][0])]
    if name == "push":
        return {"r": [(0x50, None, 0, "+r"), (0xFF, 6, 0, "r")], "m": [(0xFF, 6, 0, "m")], "i": [(0x6A, None, 1, None)]}[kinds[0]]
    if name == "pop": return [(0x58, None, 0, "+r")]
    if name == "bswap": return [(0x0FC8, None, 0, "+r")]
    if name == "bsr": return [(0x0FBD, None, 0, ks[0][0])]
    if name == "xchg": return [(0x87, None, 0, ks[1][0])]
    if name in ("shl", "shr", "sar"):
        k = {"shl": 4, "shr": 5, "sar": 7}[name]
        if len(ks) == 1: return [(0xD1, k, 0, ks[0][0])]
        return [(0xD3 if ks[0] == "cl" else 0xC1, k, 1 if ks[0] == "imm" else 0, ks[1][0])]
    raise ValueError(f"no rows for {mn} {kinds}")


def width(mn):
    """The width of the operation, as far as prefixes go."""
    if mn[0] == "j" or mn.startswith("set") or mn in ("callq", "retq", "syscall", "prefetcht0"): return 32
    return {"b": 8, "w": 16, "l": 32, "q": 64}[mn[-1]]


NO_REXW = ("pushq", "popq")         # 64 bits wide without REX.W


def forms(path=W / "notes/FORMS.tsv"):
    return [tuple(l.split("\t")[:2]) for l in pathlib.Path(path).read_text().splitlines()[1:]]


def segments(path):
    """The executable segments of an ELF file: (address, bytes)."""
    d = pathlib.Path(path).read_bytes()
    off, n = struct.unpack_from("<Q", d, 32)[0], struct.unpack_from("<H", d, 56)[0]
    out = []
    for k in range(n):
        kind, flags, at, va, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", d, off + 56 * k)
        if kind == 1 and flags & 1: out.append((va, d[at:at + size]))
    return out
