import RattleSide

/-!
# Tests of Rattle's side

At least one instruction for each mnemonic of `notes/FORMS.tsv`. Every expected value was worked out by hand
from the manuals' description of the instruction and can be checked the same way. The expected set must equal
the set that `rattleFull` gives (`classify` answers `same`), on both vendors unless a line names one.

A flag pattern lists CF PF AF ZF SF OF: `0`, `1`, `*` for either value, `=` for unchanged.
-/

open XCheck XCheck.Rattle

namespace RattleSideTest

/-- Page 0x20 holds 0x402000 at 0x20100, 0x1122334455667788 at 0x20300 and 0xfffffffe at 0x20308; 0x21 is
zero; 0x22 is not mapped; 0x23 cannot be written. -/
def mem : Mem :=
  [{ number := 0x20, over := [(0x20101, 0x20), (0x20102, 0x40),
      (0x20300, 0x88), (0x20301, 0x77), (0x20302, 0x66), (0x20303, 0x55),
      (0x20304, 0x44), (0x20305, 0x33), (0x20306, 0x22), (0x20307, 0x11),
      (0x20308, 0xfe), (0x20309, 0xff), (0x2030a, 0xff), (0x2030b, 0xff)] },
   { number := 0x21 }, { number := 0x23, writable := false }]

def reg (n : String) : Fin 16 := .ofNat 16 (regNames.idxOf n)

def setRegs (r : Vector UInt64 16) (l : List (String × UInt64)) : Vector UInt64 16 :=
  l.foldl (fun r x => r.set (reg x.1) x.2) r

/-- `flags` is a pattern without `*` and `=`. -/
def bits (flags : String) : Flags :=
  let l := flags.toList.map (· == '1')
  ⟨l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!⟩

def base (flags : String) (l : List (String × UInt64)) : State :=
  { regs := setRegs (.replicate 16 0x7777)
      ([("rax", 5), ("rcx", 3), ("rdx", 0), ("rbx", 7), ("rsp", 0x20100), ("rsi", 0x20300)] ++ l)
    rip := 0x401000, flags := bits flags, mem := mem }

def expand (start : Flags) (pattern : String) : BitVec 64 :=
  (List.range 64).foldl (init := 0#64) fun acc i =>
    let ok := (List.range 6).all fun k =>
      match pattern.toList[k]! with
      | '0' => !i.testBit k
      | '1' => i.testBit k
      | '=' => i.testBit k == start.index.testBit k
      | _ => true
    if ok then acc ||| BitVec.twoPow 64 i else acc

/-- One expected end state. `rip` counts from the end of the instruction. -/
structure End where
  regs : List (String × UInt64) := []
  flags : List String := ["======"]
  mem : List (UInt64 × UInt8) := []
  rip : Int := 0

structure Test where
  name : String
  bytes : List UInt8
  text : String
  start : String := "000000"
  regs : List (String × UInt64) := []
  ends : List End := []
  faults : List Fault := []
  only : Option X86.Vendor := none

def expected (t : Test) : Outcomes :=
  let s := base t.start t.regs
  { nexts := t.ends.map fun e =>
      ⟨{ regs := setRegs s.regs e.regs
         rip := s.rip + .ofNat t.bytes.length + (UInt64.ofBitVec (BitVec.ofInt 64 e.rip))
         df := false, changed := e.mem }, e.flags.foldl (fun acc p => acc ||| expand s.flags p) 0#64⟩
    faults := t.faults }

/-- Returns what is wrong, if anything. With the shape choices free, an access across pages has more orders than
the budget admits. The set must then be marked incomplete and still hold just the expected outcomes. -/
def check (v : X86.Vendor) (sh : Shapes) (t : Test) : List String :=
  -- Three more bytes follow, which must not be read.
  let (r, _) := rattleFull v sh (t.bytes ++ [0x90, 0xCC, 0x06]) (base t.start t.regs)
  let who := s!"{t.name} ({if v == .intel then "intel" else "amd"}, {if sh.areFixed then "fixed" else "free"})"
  (if r.decoded == some t.text then [] else [s!"{who}: text is {r.decoded}, not {t.text}"]) ++
  (if r.length == t.bytes.length then [] else [s!"{who}: length is {r.length}"]) ++
  match r.result with
  | .allowed o =>
    if classify (expected t) o == .same then []
    else if !sh.areFixed && !o.complete && classify (expected t) { o with complete := true } == .same then []
    else [s!"{who}: {(classify (expected t) o).text}\n  wanted {(expected t).toJson.compress}\n  got    {o.toJson.compress}"]
  | .notCompared why note => [s!"{who}: not compared, {why.text} {note}"]

def big : UInt64 := 0x8000000000000000
def ones : UInt64 := 0xffffffffffffffff
def w8 (a : UInt64) (l : List UInt8) : List (UInt64 × UInt8) :=
  l.zipIdx.map fun x => (a + .ofNat x.2, x.1)

def tests : List Test := [
  { name := "adcq", bytes := [0x48, 0x11, 0xc8], text := "adc.64 rax, rcx", start := "100000"
    ends := [{ regs := [("rax", 9)], flags := ["010000"] }] },
  { name := "addl", bytes := [0x83, 0xc0, 0xff], text := "add.32 eax, 0xffffffff"
    regs := [("rax", 0xffffffff00000005)], ends := [{ regs := [("rax", 4)], flags := ["101000"] }] },
  { name := "addq", bytes := [0x48, 0x01, 0x0e], text := "add.64 [rsi], rcx"
    ends := [{ mem := [(0x20300, 0x8b)], flags := ["010000"] }] },
  { name := "addq", bytes := [0x48, 0x01, 0xd8], text := "add.64 rax, rbx"
    regs := [("rax", 0x7fffffffffffffff), ("rbx", 1)], ends := [{ regs := [("rax", big)], flags := ["011011"] }] },
  { name := "addw", bytes := [0x66, 0x83, 0xc0, 0x01], text := "add.16 ax, 0x1"
    regs := [("rax", 0x123456789abcffff)]
    ends := [{ regs := [("rax", 0x123456789abc0000)], flags := ["111100"] }] },
  { name := "andb", bytes := [0x80, 0x26, 0x0f], text := "and.8 [rsi], 0xf"
    ends := [{ mem := [(0x20300, 8)], flags := ["00*000"] }] },
  { name := "andl", bytes := [0x21, 0xd8], text := "and.32 eax, ebx"
    regs := [("rax", 0xffffffff0000000c), ("rbx", 0xa)], ends := [{ regs := [("rax", 8)], flags := ["00*000"] }] },
  { name := "andq", bytes := [0x48, 0x21, 0xd8], text := "and.64 rax, rbx", start := "100011"
    regs := [("rax", 0xf0), ("rbx", 0x0f)], ends := [{ regs := [("rax", 0)], flags := ["01*100"] }] },
  -- Intel: the other flags are kept, or cleared with PF left open. AMD: all but ZF are undefined.
  { name := "bsrl", bytes := [0x0f, 0xbd, 0xc3], text := "bsr.32 eax, ebx", start := "111111", only := some .intel
    regs := [("rax", ones), ("rbx", 0x10)], ends := [{ regs := [("rax", 4)], flags := ["111011", "0*0000"] }] },
  { name := "bsrl", bytes := [0x0f, 0xbd, 0xc3], text := "bsr.32 eax, ebx", start := "111111", only := some .amd
    regs := [("rax", ones), ("rbx", 0x10)], ends := [{ regs := [("rax", 4)], flags := ["***0**"] }] },
  { name := "bsrq", bytes := [0x48, 0x0f, 0xbd, 0xc3], text := "bsr.64 rax, rbx", only := some .intel
    regs := [("rbx", big)], ends := [{ regs := [("rax", 63)], flags := ["0*0000"] }] },
  { name := "bsrq", bytes := [0x48, 0x0f, 0xbd, 0xc3], text := "bsr.64 rax, rbx", only := some .amd
    regs := [("rbx", big)], ends := [{ regs := [("rax", 63)], flags := ["***0**"] }] },
  { name := "bswapl", bytes := [0x0f, 0xc8], text := "bswap.32 eax"
    regs := [("rax", 0xffffffff11223344)], ends := [{ regs := [("rax", 0x44332211)] }] },
  { name := "bswapq", bytes := [0x48, 0x0f, 0xc8], text := "bswap.64 rax"
    regs := [("rax", 0x0102030405060708)], ends := [{ regs := [("rax", 0x0807060504030201)] }] },
  { name := "callq", bytes := [0xe8, 0x10, 0, 0, 0], text := "call rel=16"
    ends := [{ regs := [("rsp", 0x200f8)], rip := 16, mem := w8 0x200f8 [0x05, 0x10, 0x40] }] },
  { name := "cmovael", bytes := [0x0f, 0x43, 0xc3], text := "cmovnc.32 eax, ebx"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 7)] }] },
  { name := "cmovaeq", bytes := [0x48, 0x0f, 0x43, 0xc3], text := "cmovnc.64 rax, rbx", start := "100000"
    regs := [("rax", ones)], ends := [{}] },
  -- A 32-bit move that is not made still clears the upper half.
  { name := "cmoval", bytes := [0x0f, 0x47, 0xc3], text := "cmova.32 eax, ebx", start := "100000"
    regs := [("rax", 0xffffffff00000005)], ends := [{ regs := [("rax", 5)] }] },
  { name := "cmovaq", bytes := [0x48, 0x0f, 0x47, 0xc3], text := "cmova.64 rax, rbx"
    ends := [{ regs := [("rax", 7)] }] },
  { name := "cmovbl", bytes := [0x0f, 0x42, 0x06], text := "cmovc.32 eax, [rsi]", start := "100000"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 0x55667788)] }] },
  { name := "cmovbq", bytes := [0x48, 0x0f, 0x42, 0xc3], text := "cmovc.64 rax, rbx", start := "100000"
    ends := [{ regs := [("rax", 7)] }] },
  { name := "cmovel", bytes := [0x0f, 0x44, 0xc3], text := "cmovz.32 eax, ebx", start := "000100"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 7)] }] },
  { name := "cmoveq", bytes := [0x48, 0x0f, 0x44, 0x06], text := "cmovz.64 rax, [rsi]", start := "000100"
    ends := [{ regs := [("rax", 0x1122334455667788)] }] },
  { name := "cmovnel", bytes := [0x0f, 0x45, 0xc3], text := "cmovnz.32 eax, ebx"
    ends := [{ regs := [("rax", 7)] }] },
  { name := "cmovneq", bytes := [0x48, 0x0f, 0x45, 0xc3], text := "cmovnz.64 rax, rbx", start := "000100"
    ends := [{}] },
  { name := "cmpb", bytes := [0x80, 0xf8, 0x06], text := "cmp.8 al, 0x6", ends := [{ flags := ["111010"] }] },
  { name := "cmpb", bytes := [0x80, 0xfc, 0x05], text := "cmp.8 ah, 0x5"
    regs := [("rax", 0x0500)], ends := [{ flags := ["010100"] }] },
  { name := "cmpl", bytes := [0x3b, 0x06], text := "cmp.32 eax, [rsi]"
    regs := [("rax", 0x55667788)], ends := [{ flags := ["010100"] }] },
  { name := "cmpq", bytes := [0x48, 0x39, 0xd8], text := "cmp.64 rax, rbx"
    regs := [("rax", big), ("rbx", 1)], ends := [{ flags := ["011001"] }] },
  { name := "cmpw", bytes := [0x66, 0x39, 0xd8], text := "cmp.16 ax, bx"
    regs := [("rax", 1), ("rbx", 2)], ends := [{ flags := ["111010"] }] },
  { name := "decq", bytes := [0x48, 0xff, 0xc8], text := "dec.64 rax", start := "100000"
    regs := [("rax", 0)], ends := [{ regs := [("rax", ones)], flags := ["111010"] }] },
  { name := "divl", bytes := [0xf7, 0xf3], text := "div.32 ebx"
    regs := [("rax", 0), ("rdx", 1), ("rbx", 2)]
    ends := [{ regs := [("rax", 0x80000000), ("rdx", 0)], flags := ["******"] }] },
  { name := "divl by zero", bytes := [0xf7, 0xf3], text := "div.32 ebx"
    regs := [("rbx", 0xff00000000)], faults := [.divide] },
  { name := "divl too large", bytes := [0xf7, 0xf3], text := "div.32 ebx"
    regs := [("rdx", 1), ("rbx", 1)], faults := [.divide] },
  { name := "divq", bytes := [0x48, 0xf7, 0xf3], text := "div.64 rbx"
    regs := [("rax", 100)], ends := [{ regs := [("rax", 14), ("rdx", 2)], flags := ["******"] }] },
  { name := "imull", bytes := [0x6b, 0xc3, 0x03], text := "imul.32 eax, ebx, 0x3"
    ends := [{ regs := [("rax", 21)], flags := ["0****0"] }] },
  { name := "imulq", bytes := [0x48, 0x0f, 0xaf, 0xc3], text := "imul.64 rax, rbx"
    regs := [("rax", 0x4000000000000000), ("rbx", 4)], ends := [{ regs := [("rax", 0)], flags := ["1****1"] }] },
  { name := "incq", bytes := [0x48, 0xff, 0xc0], text := "inc.64 rax", start := "100000"
    regs := [("rax", 15)], ends := [{ regs := [("rax", 16)], flags := ["101000"] }] },
  { name := "jmp", bytes := [0xeb, 0xfe], text := "jmp rel=-2", ends := [{ rip := -2 }] },
  { name := "jmp", bytes := [0xe9, 0, 1, 0, 0], text := "jmp rel=256", ends := [{ rip := 256 }] },
  { name := "leal", bytes := [0x8d, 0x44, 0x8b, 0x01], text := "lea.32 eax, [rbx+rcx*4+1]"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 20)] }] },
  -- 0x401007 - 4
  { name := "leaq", bytes := [0x48, 0x8d, 0x05, 0xfc, 0xff, 0xff, 0xff], text := "lea.64 rax, [rip-4]"
    ends := [{ regs := [("rax", 0x401003)] }] },
  { name := "movabsq", bytes := [0x48, 0xb8, 8, 7, 6, 5, 4, 3, 2, 1], text := "mov.64 rax, 0x102030405060708"
    ends := [{ regs := [("rax", 0x0102030405060708)] }] },
  { name := "movb", bytes := [0xc6, 0x06, 0xab], text := "mov.8 [rsi], 0xab", ends := [{ mem := [(0x20300, 0xab)] }] },
  { name := "movb", bytes := [0x8a, 0x06], text := "mov.8 al, [rsi]"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 0xffffffffffffff88)] }] },
  { name := "movl", bytes := [0x8b, 0x06], text := "mov.32 eax, [rsi]"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 0x55667788)] }] },
  { name := "movl", bytes := [0x89, 0x06], text := "mov.32 [rsi], eax"
    regs := [("rax", 0x1deadbeef)], ends := [{ mem := w8 0x20300 [0xef, 0xbe, 0xad, 0xde] }] },
  { name := "movq", bytes := [0x48, 0x8b, 0x06], text := "mov.64 rax, [rsi]"
    ends := [{ regs := [("rax", 0x1122334455667788)] }] },
  -- Across the boundary of the two mapped pages.
  { name := "movq", bytes := [0x48, 0x89, 0x06], text := "mov.64 [rsi], rax"
    regs := [("rax", 0x0102030405060708), ("rsi", 0x20ffd)]
    ends := [{ mem := w8 0x20ffd [8, 7, 6, 5, 4, 3, 2, 1] }] },
  { name := "movslq", bytes := [0x48, 0x63, 0x46, 0x08], text := "movsx.64.32 rax, [rsi+8]"
    ends := [{ regs := [("rax", 0xfffffffffffffffe)] }] },
  { name := "movw", bytes := [0x66, 0x89, 0xd8], text := "mov.16 ax, bx"
    regs := [("rax", ones), ("rbx", 0x12345)], ends := [{ regs := [("rax", 0xffffffffffff2345)] }] },
  { name := "movzbl", bytes := [0x0f, 0xb6, 0xc7], text := "movzx.32.8 eax, bh"
    regs := [("rax", ones), ("rbx", 0xabcd)], ends := [{ regs := [("rax", 0xab)] }] },
  { name := "movzwl", bytes := [0x0f, 0xb7, 0x06], text := "movzx.32.16 eax, [rsi]"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 0x7788)] }] },
  { name := "mulq", bytes := [0x48, 0xf7, 0xe3], text := "mul.64 rbx"
    regs := [("rax", big), ("rbx", 2)], ends := [{ regs := [("rax", 0), ("rdx", 1)], flags := ["1****1"] }] },
  { name := "negl", bytes := [0xf7, 0xd8], text := "neg.32 eax"
    regs := [("rax", 1)], ends := [{ regs := [("rax", 0xffffffff)], flags := ["111010"] }] },
  { name := "negq", bytes := [0x48, 0xf7, 0xd8], text := "neg.64 rax", start := "111111"
    regs := [("rax", 0)], ends := [{ flags := ["010100"] }] },
  { name := "notl", bytes := [0xf7, 0xd0], text := "not.32 eax"
    regs := [("rax", 0xffffffff0000ffff)], ends := [{ regs := [("rax", 0xffff0000)] }] },
  { name := "notq", bytes := [0x48, 0xf7, 0xd0], text := "not.64 rax"
    regs := [("rax", 0)], ends := [{ regs := [("rax", ones)] }] },
  { name := "orl", bytes := [0x09, 0xd8], text := "or.32 eax, ebx", start := "100001"
    regs := [("rax", 0xf0), ("rbx", 0x0f)], ends := [{ regs := [("rax", 0xff)], flags := ["01*000"] }] },
  { name := "orq", bytes := [0x48, 0x0b, 0x06], text := "or.64 rax, [rsi]"
    regs := [("rax", big)], ends := [{ regs := [("rax", 0x9122334455667788)], flags := ["01*010"] }] },
  { name := "orw", bytes := [0x66, 0x0b, 0x06], text := "or.16 ax, [rsi]"
    regs := [("rax", 0xffff0000)], ends := [{ regs := [("rax", 0xffff7788)], flags := ["01*000"] }] },
  { name := "popq", bytes := [0x58], text := "pop.64 rax"
    ends := [{ regs := [("rax", 0x402000), ("rsp", 0x20108)] }] },
  -- The loaded value wins over the increment.
  { name := "popq", bytes := [0x5c], text := "pop.64 rsp", ends := [{ regs := [("rsp", 0x402000)] }] },
  -- A hint: no fault, though the page is not mapped.
  { name := "prefetcht0", bytes := [0x0f, 0x18, 0x0e], text := "prefetcht0 [rsi]"
    regs := [("rsi", 0x22000)], ends := [{}] },
  { name := "pushq", bytes := [0x6a, 0xfe], text := "push.64 0xfffffffffffffffe"
    ends := [{ regs := [("rsp", 0x200f8)], mem := w8 0x200f8 [0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] }] },
  -- The old stack pointer, 0x20100, is stored. Its lowest byte is zero, as before.
  { name := "pushq", bytes := [0x54], text := "push.64 rsp"
    ends := [{ regs := [("rsp", 0x200f8)], mem := w8 0x200f9 [1, 2] }] },
  -- From the end of RET, 0x401001, to 0x402000.
  { name := "retq", bytes := [0xc3], text := "ret", ends := [{ regs := [("rsp", 0x20108)], rip := 0xfff }] },
  -- Bit 3 goes to CF. OF is zero, or open under `sarFreesOverflow`, which both vendors may show.
  { name := "sarq", bytes := [0x48, 0xc1, 0xf8, 0x04], text := "sar.64 rax, 0x4"
    regs := [("rax", 0xffffffffffffff00)], ends := [{ regs := [("rax", 0xfffffffffffffff0)], flags := ["01*01*"] }] },
  { name := "sbbq", bytes := [0x48, 0x19, 0xd8], text := "sbb.64 rax, rbx", start := "100000"
    regs := [("rax", 0), ("rbx", 0)], ends := [{ regs := [("rax", ones)], flags := ["111010"] }] },
  { name := "setb", bytes := [0x0f, 0x92, 0xc0], text := "setc.8 al", start := "100000"
    regs := [("rax", 0xffff)], ends := [{ regs := [("rax", 0xff01)] }] },
  { name := "sete", bytes := [0x0f, 0x94, 0xc0], text := "setz.8 al"
    regs := [("rax", 0xffff)], ends := [{ regs := [("rax", 0xff00)] }] },
  { name := "setne", bytes := [0x0f, 0x95, 0xc4], text := "setnz.8 ah"
    regs := [("rax", 0xffff)], ends := [{ regs := [("rax", 0x01ff)] }] },
  { name := "shll", bytes := [0xc1, 0xe0, 0x04], text := "shl.32 eax, 0x4"
    regs := [("rax", 0xffffffff10000001)], ends := [{ regs := [("rax", 0x10)], flags := ["10*00*"] }] },
  -- A count of 64 is masked to zero, and nothing changes.
  { name := "shlq", bytes := [0x48, 0xd3, 0xe0], text := "shl.64 rax, cl", start := "101010"
    regs := [("rcx", 64)], ends := [{}] },
  { name := "shlq", bytes := [0x48, 0xd3, 0xe0], text := "shl.64 rax, cl"
    regs := [("rcx", 1), ("rax", 0x4000000000000000)], ends := [{ regs := [("rax", big)], flags := ["01*011"] }] },
  { name := "shrl", bytes := [0xd1, 0xe8], text := "shr.32 eax, 0x1"
    regs := [("rax", 0x80000001)], ends := [{ regs := [("rax", 0x40000000)], flags := ["11*001"] }] },
  { name := "shrq", bytes := [0x48, 0xc1, 0xe8, 0x3f], text := "shr.64 rax, 0x3f"
    regs := [("rax", big)], ends := [{ regs := [("rax", 1)], flags := ["00*00*"] }] },
  { name := "subl", bytes := [0x29, 0xd8], text := "sub.32 eax, ebx"
    regs := [("rax", 3), ("rbx", 5)], ends := [{ regs := [("rax", 0xfffffffe)], flags := ["101010"] }] },
  { name := "subq", bytes := [0x48, 0x2b, 0x06], text := "sub.64 rax, [rsi]"
    regs := [("rax", 0x1122334455667788)], ends := [{ regs := [("rax", 0)], flags := ["010100"] }] },
  { name := "testb", bytes := [0x84, 0xc0], text := "test.8 al, al"
    regs := [("rax", 0x80)], ends := [{ flags := ["00*010"] }] },
  { name := "testl", bytes := [0x85, 0xc0], text := "test.32 eax, eax", start := "100001"
    regs := [("rax", 0xffffffff00000000)], ends := [{ flags := ["01*100"] }] },
  { name := "testq", bytes := [0x48, 0x85, 0xc0], text := "test.64 rax, rax"
    regs := [("rax", big)], ends := [{ flags := ["01*010"] }] },
  { name := "testw", bytes := [0x66, 0x85, 0xc0], text := "test.16 ax, ax"
    regs := [("rax", 0x8000)], ends := [{ flags := ["01*010"] }] },
  { name := "xchgq", bytes := [0x48, 0x87, 0xd8], text := "xchg.64 rax, rbx"
    ends := [{ regs := [("rax", 7), ("rbx", 5)] }] },
  { name := "xorb", bytes := [0x30, 0xd8], text := "xor.8 al, bl"
    regs := [("rax", 0x12ff), ("rbx", 0x0f)], ends := [{ regs := [("rax", 0x12f0)], flags := ["01*010"] }] },
  { name := "xorl", bytes := [0x31, 0xc0], text := "xor.32 eax, eax", start := "111111"
    regs := [("rax", ones)], ends := [{ regs := [("rax", 0)], flags := ["01*100"] }] },
  { name := "xorq", bytes := [0x48, 0x31, 0xd8], text := "xor.64 rax, rbx"
    regs := [("rax", big), ("rbx", 1)], ends := [{ regs := [("rax", big + 1)], flags := ["00*010"] }] },
  -- Memory faults.
  { name := "load, not mapped", bytes := [0x48, 0x8b, 0x06], text := "mov.64 rax, [rsi]"
    regs := [("rsi", 0x22000)], faults := [.memory] },
  { name := "load that runs into a page that is not mapped", bytes := [0x48, 0x8b, 0x06], text := "mov.64 rax, [rsi]"
    regs := [("rsi", 0x21ffc)], faults := [.memory] },
  { name := "store to a page without w", bytes := [0x48, 0x89, 0x06], text := "mov.64 [rsi], rax"
    regs := [("rsi", 0x23000)], faults := [.memory] },
  { name := "load from a page without w", bytes := [0x48, 0x8b, 0x06], text := "mov.64 rax, [rsi]"
    regs := [("rsi", 0x23000)], ends := [{ regs := [("rax", 0)] }] },
  { name := "load, not canonical", bytes := [0x48, 0x8b, 0x06], text := "mov.64 rax, [rsi]"
    regs := [("rsi", 0x800000000000)], faults := [.memory] },
  { name := "push, not canonical", bytes := [0x50], text := "push.64 rax"
    regs := [("rsp", big)], faults := [.memory] },
  -- AMD's manual lets CMOV skip its load when the condition fails (`cmovSkipsLoad`), so both are allowed there.
  { name := "cmov not taken, not mapped", bytes := [0x48, 0x0f, 0x44, 0x06], text := "cmovz.64 rax, [rsi]"
    only := some .amd, regs := [("rsi", 0x22000)], ends := [{}], faults := [.memory] },
  { name := "cmov not taken, not mapped", bytes := [0x48, 0x0f, 0x44, 0x06], text := "cmovz.64 rax, [rsi]"
    only := some .intel, regs := [("rsi", 0x22000)], faults := [.memory] },
  -- BSR of zero keeps its destination. Note 1 of Intel's manual lets a 32-bit one clear the upper half.
  { name := "bsrl of zero", bytes := [0x0f, 0xbd, 0xc3], text := "bsr.32 eax, ebx", only := some .amd
    regs := [("rax", ones), ("rbx", 0)], ends := [{ flags := ["***1**"] }] },
  { name := "bsrl of zero", bytes := [0x0f, 0xbd, 0xc3], text := "bsr.32 eax, ebx", only := some .intel
    regs := [("rax", ones), ("rbx", 0)]
    ends := [{ flags := ["0*0100"] }, { regs := [("rax", 0xffffffff)], flags := ["0*0100"] }] } ]

/-- Each conditional jump, taken and not taken: name, opcode, condition, flags for each. -/
def jumps : List (String × UInt8 × String × String × String) := [
  ("ja", 0x77, "a", "000000", "100000"), ("jae", 0x73, "nc", "000000", "100000"),
  ("jb", 0x72, "c", "100000", "000000"), ("jbe", 0x76, "be", "000100", "000000"),
  ("je", 0x74, "z", "000100", "111011"), ("jg", 0x7f, "g", "000011", "000100"),
  ("jge", 0x7d, "ge", "000011", "000010"), ("jl", 0x7c, "l", "000001", "000011"),
  ("jle", 0x7e, "le", "000100", "000011"), ("jne", 0x75, "nz", "111011", "000100"),
  ("jns", 0x79, "ns", "111101", "000010"), ("js", 0x78, "s", "000010", "111101")]

def jumpTests : List Test := jumps.flatMap fun (name, op, c, taken, other) =>
  [{ name, bytes := [op, 0x10], text := s!"j{c} rel=16", start := taken, ends := [{ rip := 16 }] },
   { name, bytes := [op, 0x10], text := s!"j{c} rel=16", start := other, ends := [{}] },
   { name, bytes := [0x0f, op + 0x10, 0, 0xff, 0xff, 0xff], text := s!"j{c} rel=-256", start := taken
     ends := [{ rip := -256 }] }]

def skipOf (bytes : List UInt8) (s : State := base "000000" []) : String :=
  match (rattle .intel bytes s).result with
  | .notCompared why note => s!"{why.text} {note}"
  | .allowed _ => "compared"

/-- What must not be compared, with the reason. -/
def skips : List (String × String × String) := [
  ("syscall", skipOf [0x0f, 0x05], "syscall enters the kernel"),
  ("no bytes", skipOf [], "undecodable bytes end inside the instruction"),
  ("cut off", skipOf [0x48, 0x8b], "undecodable bytes end inside the instruction"),
  ("invalid", skipOf [0x06], "undecodable invalid"),
  ("direction flag", skipOf [0x90] { base "000000" [] with df := true },
    "outsideRules direction flag set, or a page twice or out of range"),
  ("page twice", skipOf [0x90] { base "000000" [] with mem := mem ++ mem },
    "outsideRules direction flag set, or a page twice or out of range"),
  -- BSWAP of 16 bits leaves a word open. HLT is no user instruction: it faults, and so it is compared.
  ("bswap ax", skipOf [0x66, 0x0f, 0xc8], "tooWide any number up to 65535"),
  ("hlt", skipOf [0xf4], "compared")]

/-- A small budget must not pass for a full search. -/
def budgetTest : Bool :=
  let t : Test :=
    { name := "", bytes := [0x48, 0xf7, 0xf3], text := "", regs := [("rax", 100)]
      ends := [{ regs := [("rax", 14), ("rdx", 2)], flags := ["******"] }] }
  match (rattleFull .intel .fixed t.bytes (base t.start t.regs) 10).1.result with
  | .allowed o => !o.complete && classify (expected t) o == .notCompared .incomplete
  | _ => false

/-- A change outside the shared state is seen, and a change inside it is no part of the frame. -/
def frameTest : Bool :=
  let r := startRegs (base "000000" [])
  let same (s : X86.Regs) := sameFrame s r
  same r && !same { r with vec := r.vec.set 9#5 0#512 } && !same { r with gpr := r.gpr.set .r31 0#64 } &&
    !same { r with ssp := 0#64 } && !same { r with mask := r.mask.set ⟨3#3⟩ 0#64 } &&
    !same { r with cr0 := { r.cr0 with ts := true } } && !same { r with x87 := { r.x87 with lastOpcode := 1#11 } } &&
    !same { r with busLockDue := true } && !same { r with systemFlags := .ofBits 0#64 } && !same { r with fs := { r.fs with base := 1#64 } } &&
    same { r with gpr := r.gpr.set .r15 0#64, rip := 0#64 }

/-- The start states of the tests as cases for run.sh. -/
def printCases (all : List Test) : IO Unit := do
  for (t, i) in all.zipIdx do
    IO.println (Lean.Json.mkObj [("form", .str t.name), ("stratum", .str "test"), ("case", Lean.toJson i),
      ("bytes", .str (hexBytes t.bytes)), ("state", (base t.start t.regs).toJson)]).compress

def main (args : List String) : IO UInt32 := do
  let all := tests ++ jumpTests
  if args == ["--cases"] then
    printCases all
    return 0
  let mut bad : List String := []
  let mut runs := 0
  for t in all do
    for v in [X86.Vendor.intel, .amd] do
      if t.only.all (· == v) then
        runs := runs + 2
        bad := bad ++ check v .fixed t ++ check v (.free 1) t
  for (name, got, want) in skips do
    if got != want then bad := bad ++ [s!"{name}: {got}, not {want}"]
  unless budgetTest do bad := bad ++ ["a budget of 10 was not reported"]
  unless frameTest do bad := bad ++ ["the frame check misses a change"]
  let forms := ((← IO.FS.readFile "../notes/FORMS.tsv").splitOn "\n").drop 1
  let wanted := (forms.map fun l => (l.splitOn "\t").headD "").filter (· != "") |>.eraseDups
  let have_ := "syscall" :: all.map (·.name)
  let missing := wanted.filter fun m => !have_.contains m
  unless missing.isEmpty do bad := bad ++ [s!"no test for {missing}"]
  for b in bad do IO.println b
  IO.println s!"mnemonics in FORMS.tsv: {wanted.length}, tested: {wanted.length - missing.length}"
  IO.println s!"expected sets: {all.length}, compared {runs} times (vendors, shapes fixed and free); failures: {bad.length}"
  return if bad.isEmpty then 0 else 1

end RattleSideTest

def main (args : List String) : IO UInt32 := RattleSideTest.main args
