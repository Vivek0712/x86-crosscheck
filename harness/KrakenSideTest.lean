import KrakenSide

/-!
# Tests of Kraken's side

Every form of `notes/FORMS.tsv` has at least one case below, small enough to check by hand against the vendor manuals.
The bytes were made once by an assembler (Apple clang, target x86-64) from the text beside them.

A case: form, AT&T text, bytes, start registers, start memory, changed registers, changed memory, flags after,
flags before, `rip` after.

* The instruction is at 0x400000. A register that is not named holds 0x0101010101010101 times (16 + its number), or
  0x20800 for `rsp`. It must stay as it was.
* Pages 0x10000 (two of them), 0x20000 and 0x400000 are mapped and hold zeros but for the start memory. `a:n=v` is the
  number `v` in `n` bytes at `a`.
* Flags are in the order CF PF AF ZF SF OF; `?` is "both values", `=` is "all as before". Before, all are set unless
  the case says otherwise. The set must be exactly this: one end state and these flag values.
* `divide` and `memory` are faults, `skip r` a refusal of the adapter with the reason `r`.

Then: the shortcut for memory against the full read-back on random states, and planted stray writes that the full
read-back has to report. Run by `build_kraken.sh`; a failure ends with a nonzero exit code.
-/

open XCheck

structure T where
  form : String
  asm : String
  bytes : List UInt8
  start : State
  want : Except String Outcomes

def nat (s : String) : Nat :=
  if s.startsWith "0x" then (s.toList.drop 2).foldl (fun n c =>
    16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
  else s.toNat!

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

def bytesOf : List Char → List UInt8
  | a :: b :: rest => UInt8.ofNat (nat (String.ofList ['0', 'x', a, b])) :: bytesOf rest
  | _ => []

def regsOf (r : Vector UInt64 16) (s : String) : Vector UInt64 16 :=
  (words s).foldl (init := r) fun r w =>
    match w.splitOn "=" with
    | [n, v] => r.set! (regNames.idxOf n) (UInt64.ofNat (nat v))
    | _ => panic! w

def memOf (s : String) : List (UInt64 × UInt8) :=
  (words s).flatMap fun w =>
    match w.splitOn "=" with
    | [l, v] => match l.splitOn ":" with
      | [a, n] => (List.range (nat n)).map fun i => (UInt64.ofNat (nat a + i), UInt8.ofNat (nat v / 256 ^ i))
      | _ => panic! w
    | _ => panic! w

def regs0 : Vector UInt64 16 :=
  (Vector.ofFn fun i => 0x0101010101010101 * UInt64.ofNat (16 + i.val)).set! 4 0x20800

def pages (m : List (UInt64 × UInt8)) : Mem :=
  [0x20, 0x10, 0x400, 0x11].map fun n =>
    { number := n, writable := n != 0x400, executable := n == 0x400, over := m.filter (·.1 / 4096 == n) }

/-- All flag values that fit a pattern. -/
def flagSet (p : String) : BitVec 64 :=
  (List.range 64).foldl (init := 0#64) fun m i =>
    if (p.toList.zipIdx).all fun (c, k) => c == '?' || (c == '1') == i.testBit k then m ||| BitVec.twoPow 64 i else m

def flagsOf (p : String) : Flags :=
  Flags.ofIndex ((p.toList.zipIdx).foldl (fun n (c, k) => if c == '1' then n + 2 ^ k else n) 0)

def t (form asm hex regs mem out memOut flags : String) (flags0 : String := "111111") (rip : UInt64 := 0) : T :=
  let bytes := bytesOf hex.toList
  let start := { regs := regsOf regs0 regs, rip := 0x400000, flags := flagsOf flags0, mem := pages (memOf mem) }
  { form, asm, bytes, start,
    want :=
      if flags == "divide" then .ok { faults := [.divide] }
      else if flags == "memory" then .ok { faults := [.memory] }
      else if flags.startsWith "skip " then .error ((flags.splitOn " ")[1]!)
      else .ok { nexts := [⟨{
          regs := regsOf start.regs out
          rip := if rip == 0 then 0x400000 + UInt64.ofNat bytes.length else rip
          df := false
          changed := (memOf memOut).filter fun x => start.mem.byte? x.1 != some x.2 },
        flagSet (if flags == "=" then flags0 else flags)⟩] } }

def cases : List T := [
-- CASES BEGIN
  t "adcq imm,r64" "adcq $1,%rax" "4883d001" "rax=0xffffffffffffffff" "" "rax=1" "" "101000" "100000",
  t "adcq m64,r64" "adcq (%rbx),%rax" "481303" "rax=2 rbx=0x10000" "0x10000:8=3" "rax=5" "" "010000" "011111",
  t "adcq r64,m64" "adcq %rax,(%rbx)" "481103" "rax=0x10 rbx=0x10000" "0x10000:8=0xf" "" "0x10000:8=0x20" "001000" "100000",
  t "adcq r64,r64" "adcq %rcx,%rax" "4811c8" "rax=0x7fffffffffffffff rcx=0" "" "rax=0x8000000000000000" "" "011011" "100000",
  t "addl imm,m32" "addl $0x10,4(%rbx)" "83430410" "rbx=0x10000" "0x10004:4=0xfffffff0" "" "0x10004:4=0" "110100",
  t "addl imm,r32" "addl $1,%eax" "83c001" "rax=0xffffffff7fffffff" "" "rax=0x80000000" "" "011011",
  t "addl r32,m32" "addl %eax,(%rbx)" "0103" "rax=0xaaaaaaaa00000003 rbx=0x10000" "0x10000:4=4" "" "0x10000:4=7" "000000",
  t "addl r32,r32" "addl %ecx,%eax" "01c8" "rax=0x80000000 rcx=0x80000000" "" "rax=0" "" "110101",
  t "addq imm,m64" "addq $-1,(%rbx)" "488303ff" "rbx=0x10000" "0x10000:8=1" "" "0x10000:8=0" "111100",
  t "addq imm,r64" "addq $0x20,%rax" "4883c020" "rax=0x10" "" "rax=0x30" "" "010000",
  t "addq m64,r64" "addq 8(%rbx,%rcx,4),%rax" "4803448b08" "rax=1 rbx=0x10000 rcx=2" "0x10010:8=0x100" "rax=0x101" "" "000000",
  t "addq r64,m64" "addq %r12,(%r13)" "4d016500" "r12=1 r13=0x10000" "0x10000:8=0xff" "" "0x10000:8=0x100" "011000",
  t "addq r64,r64" "addq %rbx,%rax" "4801d8" "rax=5 rbx=3" "" "rax=8" "" "000000",
  t "addw imm,r16" "addw $1,%ax" "6683c001" "rax=0x123456789abcffff" "" "rax=0x123456789abc0000" "" "111100",
  t "andb imm,m8" "andb $0x0f,(%rbx)" "80230f" "rbx=0x10000" "0x10000:1=0xf5" "" "0x10000:1=5" "01?000",
  t "andl imm,r32" "andl $0xff,%eax" "25ff000000" "rax=0xffffffff12345678" "" "rax=0x78" "" "01?000",
  t "andl m32,r32" "andl (%rbx),%eax" "2303" "rax=0xf0f0f0f0 rbx=0x10000" "0x10000:4=0x80000000" "rax=0x80000000" "" "01?010",
  t "andl r32,m32" "andl %eax,(%rbx)" "2103" "rax=1 rbx=0x10000" "0x10000:4=3" "" "0x10000:4=1" "00?000",
  t "andl r32,r32" "andl %ecx,%eax" "21c8" "rax=0xf0 rcx=0x0f" "" "rax=0" "" "01?100",
  t "andq imm,r64" "andq $-16,%rax" "4883e0f0" "rax=0x1237" "" "rax=0x1230" "" "01?000",
  t "andq m64,r64" "andq (%rbx),%rax" "482303" "rax=0xff00ff00ff00ff00 rbx=0x10000" "0x10000:8=0xffffffff00000000" "rax=0xff00ff0000000000" "" "01?010",
  t "andq r64,r64" "andq %rcx,%rax" "4821c8" "rax=7 rcx=2" "" "rax=2" "" "00?000",
  t "bsrl r32,r32" "bsrl %ecx,%eax" "0fbdc1" "rax=0xffffffffffffffff rcx=0xffffffff80000000" "" "rax=31" "" "???0??",
  t "bsrl r32,r32" "bsrl %ecx,%eax" "0fbdc1" "rax=0x1234567812345678 rcx=0xffffffff00000000" "" "" "" "???1??",
  t "bsrq r64,r64" "bsrq %rcx,%rax" "480fbdc1" "rcx=0x100000000" "" "rax=32" "" "???0??",
  t "bswapl r32" "bswapl %eax" "0fc8" "rax=0xffffffff11223344" "" "rax=0x44332211" "" "=",
  t "bswapq r64" "bswapq %rax" "480fc8" "rax=0x1122334455667788" "" "rax=0x8877665544332211" "" "=",
  t "callq label" "callq .+0x105" "e800010000" "rsp=0x20800" "" "rsp=0x207f8" "0x207f8:8=0x400005" "=" "111111" 0x400105,
  t "cmovael r32,r32" "cmovael %ecx,%eax" "0f43c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0x9" "" "=" "011111",
  t "cmovaeq r64,r64" "cmovaeq %rcx,%rax" "480f43c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0xffffffff00000007" "" "=" "100000",
  t "cmoval r32,r32" "cmoval %ecx,%eax" "0f47c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0x9" "" "=" "011011",
  t "cmovaq r64,r64" "cmovaq %rcx,%rax" "480f47c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0xffffffff00000007" "" "=" "000100",
  t "cmovbl m32,r32" "cmovbl (%rbx),%eax" "0f4203" "rax=0xffffffff00000007 rbx=0x10000" "0x10000:4=9" "rax=7" "" "=" "011111",
  t "cmovbl r32,r32" "cmovbl %ecx,%eax" "0f42c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0x9" "" "=" "100000",
  t "cmovbq r64,r64" "cmovbq %rcx,%rax" "480f42c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0xaaaaaaaa00000009" "" "=" "100000",
  t "cmovel r32,r32" "cmovel %ecx,%eax" "0f44c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0x9" "" "=" "000100",
  t "cmoveq m64,r64" "cmoveq (%rbx),%rax" "480f4403" "rax=1 rbx=0x10000" "0x10000:8=0x1122334455667788" "rax=0x1122334455667788" "" "=" "000100",
  t "cmoveq r64,r64" "cmoveq %rcx,%rax" "480f44c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0xffffffff00000007" "" "=" "111011",
  t "cmovnel r32,r32" "cmovnel %ecx,%eax" "0f45c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0x9" "" "=" "111011",
  t "cmovneq r64,r64" "cmovneq %rcx,%rax" "480f45c1" "rax=0xffffffff00000007 rcx=0xaaaaaaaa00000009" "" "rax=0xffffffff00000007" "" "=" "000100",
  t "cmpb imm,m8" "cmpb $5,(%rbx)" "803b05" "rbx=0x10000" "0x10000:1=5" "" "" "010100",
  t "cmpb imm,r8" "cmpb $1,%al" "3c01" "rax=0xff00" "" "" "" "111010",
  t "cmpb m8,r8" "cmpb (%rbx),%al" "3a03" "rax=0x80 rbx=0x10000" "0x10000:1=1" "" "" "001001",
  t "cmpb r8,m8" "cmpb %al,(%rbx)" "3803" "rax=1 rbx=0x10000" "0x10000:1=3" "" "" "000000",
  t "cmpb r8,r8" "cmpb %ah,%bl" "38e3" "rax=0x0201 rbx=5" "" "" "" "010000",
  t "cmpl imm,m32" "cmpl $0x10,(%rbx)" "833b10" "rbx=0x10000" "0x10000:4=0x20" "" "" "000000",
  t "cmpl imm,r32" "cmpl $-1,%eax" "83f8ff" "rax=0xffffffff" "" "" "" "010100",
  t "cmpl m32,r32" "cmpl (%rbx),%eax" "3b03" "rax=1 rbx=0x10000" "0x10000:4=2" "" "" "111010",
  t "cmpl r32,m32" "cmpl %eax,(%rbx)" "3903" "rax=1 rbx=0x10000" "0x10000:4=0x80000000" "" "" "011001",
  t "cmpl r32,r32" "cmpl %ecx,%eax" "39c8" "rax=9 rcx=4" "" "" "" "010000",
  t "cmpq imm,m64" "cmpq $0x100,(%rbx)" "48813b00010000" "rbx=0x10000" "0x10000:8=0x101" "" "" "000000",
  t "cmpq imm,r64" "cmpq $-1,%rax" "4883f8ff" "rax=0" "" "" "" "101000",
  t "cmpq m64,r64" "cmpq 0x10(%rip),%rax" "483b0510000000" "rax=7" "0x400017:8=7" "" "" "010100",
  t "cmpq m64,r64" "cmpq (%rbx),%rax" "483b03" "rax=1 rbx=0x10000" "0x10000:8=1" "" "" "010100",
  t "cmpq r64,m64" "cmpq %rax,-8(%rbx)" "483943f8" "rax=0x10 rbx=0x10010" "0x10008:8=0" "" "" "110010",
  t "cmpq r64,r64" "cmpq %rcx,%rax" "4839c8" "rax=0x8000000000000000 rcx=1" "" "" "" "011001",
  t "cmpw imm,m16" "cmpw $0x1234,(%rbx)" "66813b3412" "rbx=0x10000" "0x10000:2=0x1235" "" "" "000000",
  t "cmpw imm,r16" "cmpw $0x100,%ax" "663d0001" "rax=0xffff0000" "" "" "" "110010",
  t "cmpw r16,m16" "cmpw %ax,(%rbx)" "663903" "rax=0xbeef rbx=0x10000" "0x10000:2=0xbeef" "" "" "010100",
  t "cmpw r16,r16" "cmpw %cx,%ax" "6639c8" "rax=0x8000 rcx=1" "" "" "" "011001",
  t "decq m64" "decq (%rbx)" "48ff0b" "rbx=0x10000" "0x10000:8=0" "" "0x10000:8=0xffffffffffffffff" "111010" "111111",
  t "decq r64" "decq %rax" "48ffc8" "rax=1" "" "rax=0" "" "010100" "000000",
  t "divl r32" "divl %ecx" "f7f1" "rax=0xffffffff00000005 rcx=0x10 rdx=1" "" "rax=0x10000000 rdx=5" "" "??????",
  t "divq r64" "divq %rcx" "48f7f1" "rax=100 rcx=7 rdx=0" "" "rax=14 rdx=2" "" "??????",
  t "divq r64" "divq %rcx" "48f7f1" "rax=100 rcx=0 rdx=0" "" "" "" "divide",
  t "divq r64" "divq %rcx" "48f7f1" "rax=0 rcx=7 rdx=7" "" "" "" "divide",
  t "divl r32" "divl %ecx" "f7f1" "rax=0 rcx=0xffffffff00000000 rdx=0" "" "" "" "divide",
  t "imull imm,r32,r32" "imull $3,%ecx,%eax" "6bc103" "rcx=0x80000000" "" "rax=0x80000000" "" "1????1",
  t "imulq imm,m64,r64" "imulq $-2,(%rbx),%rax" "486b03fe" "rbx=0x10000" "0x10000:8=5" "rax=0xfffffffffffffff6" "" "0????0",
  t "imulq imm,r64,r64" "imulq $0x64,%rcx,%rax" "486bc164" "rcx=3" "" "rax=300" "" "0????0",
  t "imulq m64,r64" "imulq (%rbx),%rax" "480faf03" "rax=0x100000000 rbx=0x10000" "0x10000:8=0x100000000" "rax=0" "" "1????1",
  t "imulq r64,r64" "imulq %rcx,%rax" "480fafc1" "rax=6 rcx=7" "" "rax=42" "" "0????0",
  t "incq r64" "incq %rax" "48ffc0" "rax=0x7fffffffffffffff" "" "rax=0x8000000000000000" "" "111011" "100000",
  t "ja label" "ja .+0x12" "7710" "" "" "" "" "=" "000000" 0x400012,
  t "jae label" "jae .+0x12" "7310" "" "" "" "" "=" "100000",
  t "jb label" "jb .+0x12" "7210" "" "" "" "" "=" "100000" 0x400012,
  t "jbe label" "jbe .+0x12" "7610" "" "" "" "" "=" "000100" 0x400012,
  t "je label" "je .+0x206" "0f8400020000" "" "" "" "" "=" "000100" 0x400206,
  t "jg label" "jg .+0x12" "7f10" "" "" "" "" "=" "000011" 0x400012,
  t "jge label" "jge .+0x12" "7d10" "" "" "" "" "=" "000010",
  t "jl label" "jl .+0x12" "7c10" "" "" "" "" "=" "000010" 0x400012,
  t "jle label" "jle .+0x12" "7e10" "" "" "" "" "=" "000011",
  t "jmp label" "jmp .-0x20" "ebde" "" "" "" "" "=" "111111" 0x3fffe0,
  t "jne label" "jne .+0x12" "7510" "" "" "" "" "=" "111011" 0x400012,
  t "jns label" "jns .+0x12" "7910" "" "" "" "" "=" "000010",
  t "js label" "js .+0x12" "7810" "" "" "" "" "=" "000010" 0x400012,
  t "leal m32,r32" "leal 4(%rbx,%rcx,2),%eax" "8d444b04" "rbx=0xffffffff rcx=2" "" "rax=7" "" "=",
  t "leaq m64,r64" "leaq 0x10(%rip),%rax" "488d0510000000" "" "" "rax=0x400017" "" "=",
  t "leaq m64,r64" "leaq -8(%rsp,%rcx,8),%rax" "488d44ccf8" "rcx=2 rsp=0x20800" "" "rax=0x20808" "" "=",
  t "movabsq imm64,r64" "movabsq $0x1122334455667788,%rax" "48b88877665544332211" "" "" "rax=0x1122334455667788" "" "=",
  t "movb imm,m8" "movb $0x7f,(%rbx)" "c6037f" "rbx=0x10000" "" "" "0x10000:1=0x7f" "=",
  t "movb m8,r8" "movb (%rbx),%ah" "8a23" "rax=0x1111111111111111 rbx=0x10000" "0x10000:1=0xee" "rax=0x111111111111ee11" "" "=",
  t "movb r8,m8" "movb %sil,(%rbx)" "408833" "rsi=0x1234 rbx=0x10000" "" "" "0x10000:1=0x34" "=",
  t "movl imm,m32" "movl $0xdeadbeef,(%rbx)" "c703efbeadde" "rbx=0x10000" "" "" "0x10000:4=0xdeadbeef" "=",
  t "movl imm,r32" "movl $0xffffffff,%eax" "b8ffffffff" "" "" "rax=0xffffffff" "" "=",
  t "movl m32,r32" "movl (%rbx),%eax" "8b03" "rax=0xffffffffffffffff rbx=0x10000" "0x10000:4=0x80000001" "rax=0x80000001" "" "=",
  t "movl r32,m32" "movl %r9d,(%rbx)" "44890b" "r9=0x1122334455667788 rbx=0x10000" "" "" "0x10000:4=0x55667788" "=",
  t "movl r32,r32" "movl %eax,%eax" "89c0" "rax=0xffffffff00000001" "" "rax=1" "" "=",
  t "movq imm,m64" "movq $-2,(%rbx)" "48c703feffffff" "rbx=0x10000" "" "" "0x10000:8=0xfffffffffffffffe" "=",
  t "movq imm,r64" "movq $-1,%rax" "48c7c0ffffffff" "rax=0" "" "rax=0xffffffffffffffff" "" "=",
  t "movq m64,r64" "movq 0x10(%rip),%rax" "488b0510000000" "" "0x400017:8=0x1234" "rax=0x1234" "" "=",
  t "movq m64,r64" "movq (%rbx),%rbx" "488b1b" "rbx=0x10000" "0x10000:8=0x1234" "rbx=0x1234" "" "=",
  t "movq r64,m64" "movq %rax,-8(%rsp)" "48894424f8" "rax=0x1122334455667788 rsp=0x20800" "" "" "0x207f8:8=0x1122334455667788" "=",
  t "movq r64,r64" "movq %rsp,%rbp" "4889e5" "rsp=0x20800" "" "rbp=0x20800" "" "=",
  t "movslq m32,r64" "movslq (%rbx),%rax" "486303" "rbx=0x10000" "0x10000:4=0x80000000" "rax=0xffffffff80000000" "" "=",
  t "movw imm,m16" "movw $0x1234,(%rbx)" "66c7033412" "rbx=0x10000" "" "" "0x10000:2=0x1234" "=",
  t "movw r16,m16" "movw %cx,(%rbx)" "66890b" "rcx=0xabcd1234 rbx=0x10000" "" "" "0x10000:2=0x1234" "=",
  t "movw r16,r16" "movw %cx,%ax" "6689c8" "rax=0x1111111111111111 rcx=0x99992222" "" "rax=0x1111111111112222" "" "=",
  t "movzbl m8,r32" "movzbl (%rbx),%eax" "0fb603" "rax=0xffffffffffffffff rbx=0x10000" "0x10000:1=0xff" "rax=0xff" "" "=",
  t "movzbl r8,r32" "movzbl %ah,%ecx" "0fb6cc" "rax=0xabcd rcx=0xffffffffffffffff" "" "rcx=0xab" "" "=",
  t "movzwl m16,r32" "movzwl (%rbx),%eax" "0fb703" "rax=0xffffffffffffffff rbx=0x10000" "0x10000:2=0x8001" "rax=0x8001" "" "=",
  t "movzwl r16,r32" "movzwl %cx,%eax" "0fb7c1" "rax=0xffffffffffffffff rcx=0x12345678" "" "rax=0x5678" "" "=",
  t "mulq m64" "mulq (%rbx)" "48f723" "rax=0x8000000000000000 rbx=0x10000" "0x10000:8=4" "rax=0 rdx=2" "" "1????1",
  t "mulq r64" "mulq %rcx" "48f7e1" "rax=3 rcx=5" "" "rax=15 rdx=0" "" "0????0",
  t "negl r32" "negl %eax" "f7d8" "rax=1" "" "rax=0xffffffff" "" "111010",
  t "negq r64" "negq %rax" "48f7d8" "rax=0x8000000000000000" "" "" "" "110011",
  t "notl r32" "notl %eax" "f7d0" "rax=0xffffffff0000ffff" "" "rax=0xffff0000" "" "=",
  t "notq r64" "notq %rax" "48f7d0" "rax=0" "" "rax=0xffffffffffffffff" "" "=",
  t "orl imm,r32" "orl $0x80000000,%eax" "0d00000080" "rax=0xf" "" "rax=0x8000000f" "" "01?010",
  t "orl m32,r32" "orl (%rbx),%eax" "0b03" "rax=1 rbx=0x10000" "0x10000:4=2" "rax=3" "" "01?000",
  t "orl r32,m32" "orl %eax,(%rbx)" "0903" "rax=1 rbx=0x10000" "0x10000:4=4" "" "0x10000:4=5" "01?000",
  t "orl r32,r32" "orl %ecx,%eax" "09c8" "rax=0xffffffff00000000 rcx=0" "" "rax=0" "" "01?100",
  t "orq imm,m64" "orq $1,(%rbx)" "48830b01" "rbx=0x10000" "" "" "0x10000:8=1" "00?000",
  t "orq imm,r64" "orq $-1,%rax" "4883c8ff" "rax=0" "" "rax=0xffffffffffffffff" "" "01?010",
  t "orq m64,r64" "orq (%rbx),%rax" "480b03" "rax=1 rbx=0x10000" "0x10000:8=0x100" "rax=0x101" "" "00?000",
  t "orq r64,m64" "orq %rax,(%rbx)" "480903" "rax=0x10 rbx=0x10000" "0x10000:8=8" "" "0x10000:8=0x18" "01?000",
  t "orq r64,r64" "orq %rcx,%rax" "4809c8" "rax=0x70 rcx=7" "" "rax=0x77" "" "01?000",
  t "orw m16,r16" "orw (%rbx),%ax" "660b03" "rax=0xffffffffffff0000 rbx=0x10000" "0x10000:2=0x8000" "rax=0xffffffffffff8000" "" "01?010",
  t "popq r64" "popq %rax" "58" "rsp=0x20800" "0x20800:8=0x1234567890abcdef" "rax=0x1234567890abcdef rsp=0x20808" "" "=",
  t "popq r64" "popq %rsp" "5c" "rsp=0x20800" "0x20800:8=0x1234" "rsp=0x1234" "" "=",
  t "prefetcht0 m8" "prefetcht0 (%rbx)" "0f180b" "rbx=0x999000" "" "" "" "=",
  t "pushq imm" "pushq $-1" "6aff" "rsp=0x20800" "" "rsp=0x207f8" "0x207f8:8=0xffffffffffffffff" "=",
  t "pushq m64" "pushq (%rbx)" "ff33" "rsp=0x20800 rbx=0x10000" "0x10000:8=0x55" "rsp=0x207f8" "0x207f8:8=0x55" "=",
  t "pushq r64" "pushq %rsp" "54" "rsp=0x20800" "" "rsp=0x207f8" "0x207f8:8=0x20800" "=",
  t "retq -" "retq" "c3" "rsp=0x20800" "0x20800:8=0x401234" "rsp=0x20808" "" "=" "111111" 0x401234,
  t "sarq imm,r64" "sarq $4,%rax" "48c1f804" "rax=0x8000000000000010" "" "rax=0xf800000000000001" "" "00?01?",
  t "sbbq imm,r64" "sbbq $0,%rax" "4883d800" "rax=0" "" "rax=0xffffffffffffffff" "" "111010" "100000",
  t "sbbq m64,r64" "sbbq (%rbx),%rax" "481b03" "rax=10 rbx=0x10000" "0x10000:8=3" "rax=7" "" "000000" "011111",
  t "sbbq r64,r64" "sbbq %rcx,%rcx" "4819c9" "rcx=5" "" "rcx=0xffffffffffffffff" "" "111010" "100000",
  t "setb r8" "setb %al" "0f92c0" "rax=0x1100" "" "rax=0x1101" "" "=" "100000",
  t "sete r8" "sete %al" "0f94c0" "rax=0x11ff" "" "rax=0x1100" "" "=" "111011",
  t "setne r8" "setne %r8b" "410f95c0" "r8=0xffffffffffffff00" "" "r8=0xffffffffffffff01" "" "=" "111011",
  t "shll cl,r32" "shll %cl,%eax" "d3e0" "rax=0x80000001 rcx=0x21" "" "rax=2" "" "10?001",
  t "shll cl,r32" "shll %cl,%eax" "d3e0" "rax=0xffffffff80000001 rcx=0x20" "" "rax=0x80000001" "" "=" "101010",
  t "shll imm,r32" "shll $4,%eax" "c1e004" "rax=0x1000000f" "" "rax=0xf0" "" "11?00?",
  t "shlq cl,r64" "shlq %cl,%rax" "48d3e0" "rax=0xff rcx=8" "" "rax=0xff00" "" "01?00?",
  t "shlq cl,r64" "shlq %cl,%rax" "48d3e0" "rax=0xff rcx=0x40" "" "" "" "=" "101010",
  t "shlq imm,r64" "shlq $63,%rax" "48c1e03f" "rax=3" "" "rax=0x8000000000000000" "" "11?01?",
  t "shrl imm,r32" "shrl $4,%eax" "c1e804" "rax=0xffffffff00000018" "" "rax=1" "" "10?00?",
  t "shrl r32" "shrl %eax" "d1e8" "rax=0x80000000" "" "rax=0x40000000" "" "01?001",
  t "shrq cl,r64" "shrq %cl,%rax" "48d3e8" "rax=0xf0 rcx=4" "" "rax=0xf" "" "01?00?",
  t "shrq imm,r64" "shrq $63,%rax" "48c1e83f" "rax=0x8000000000000000" "" "rax=1" "" "00?00?",
  t "shrq r64" "shrq %rax" "48d1e8" "rax=1" "" "rax=0" "" "11?100",
  t "subl imm,m32" "subl $1,(%rbx)" "832b01" "rbx=0x10000" "0x10000:4=0" "" "0x10000:4=0xffffffff" "111010",
  t "subl imm,r32" "subl $5,%eax" "83e805" "rax=0xffffffff00000005" "" "rax=0" "" "010100",
  t "subl m32,r32" "subl (%rbx),%eax" "2b03" "rax=0x80000000 rbx=0x10000" "0x10000:4=1" "rax=0x7fffffff" "" "011001",
  t "subl r32,r32" "subl %ecx,%eax" "29c8" "rax=3 rcx=1" "" "rax=2" "" "000000",
  t "subq imm,m64" "subq $0x80,(%rbx)" "48812b80000000" "rbx=0x10000" "0x10000:8=0x100" "" "0x10000:8=0x80" "000000",
  t "subq imm,r64" "subq $0x18,%rsp" "4883ec18" "rsp=0x20800" "" "rsp=0x207e8" "" "011000",
  t "subq m64,r64" "subq (%rbx),%rax" "482b03" "rax=5 rbx=0x10000" "0x10000:8=7" "rax=0xfffffffffffffffe" "" "101010",
  t "subq r64,m64" "subq %rax,(%rbx)" "482903" "rax=8 rbx=0x10000" "0x10000:8=9" "" "0x10000:8=1" "000000",
  t "subq r64,r64" "subq %rcx,%rax" "4829c8" "rax=0 rcx=0x8000000000000000" "" "rax=0x8000000000000000" "" "110011",
  t "syscall -" "syscall" "0f05" "" "" "" "" "skip syscall",
  t "testb imm,m8" "testb $0x80,(%rbx)" "f60380" "rbx=0x10000" "0x10000:1=0x80" "" "" "00?010",
  t "testb imm,r8" "testb $1,%al" "a801" "rax=0xfffe" "" "" "" "01?100",
  t "testb r8,r8" "testb %al,%al" "84c0" "rax=0xff03" "" "" "" "01?000",
  t "testl imm,m32" "testl $0x100,(%rbx)" "f70300010000" "rbx=0x10000" "0x10000:4=0x100" "" "" "01?000",
  t "testl imm,r32" "testl $0x80000000,%ecx" "f7c100000080" "rcx=0x7fffffff" "" "" "" "01?100",
  t "testl r32,m32" "testl %eax,(%rbx)" "8503" "rax=1 rbx=0x10000" "0x10000:4=7" "" "" "00?000",
  t "testl r32,r32" "testl %eax,%eax" "85c0" "rax=0x80000000" "" "" "" "01?010",
  t "testq imm,r64" "testq $-1,%rcx" "48f7c1ffffffff" "rcx=1" "" "" "" "00?000",
  t "testq r64,m64" "testq %rax,(%rbx)" "488503" "rax=6 rbx=0x10000" "0x10000:8=3" "" "" "00?000",
  t "testq r64,r64" "testq %rax,%rax" "4885c0" "rax=0" "" "" "" "01?100",
  t "testw r16,r16" "testw %ax,%ax" "6685c0" "rax=0xffff0000" "" "" "" "01?100",
  t "xchgq r64,r64" "xchgq %rbx,%rcx" "4887cb" "rbx=1 rcx=2" "" "rbx=2 rcx=1" "" "=",
  t "xorb r8,r8" "xorb %cl,%al" "30c8" "rax=0x11ff rcx=0x0f" "" "rax=0x11f0" "" "01?010",
  t "xorl imm,r32" "xorl $0xff,%eax" "35ff000000" "rax=0xfe" "" "rax=1" "" "00?000",
  t "xorl r32,r32" "xorl %eax,%eax" "31c0" "rax=0xffffffffffffffff" "" "rax=0" "" "01?100",
  t "xorq imm,r64" "xorq $-1,%rax" "4883f0ff" "rax=1" "" "rax=0xfffffffffffffffe" "" "00?010",
  t "xorq m64,r64" "xorq (%rbx),%rax" "483303" "rax=5 rbx=0x10000" "0x10000:8=6" "rax=3" "" "01?000",
  t "xorq r64,r64" "xorq %rcx,%rax" "4831c8" "rax=0x10 rcx=1" "" "rax=0x11" "" "01?000",
  t "extra" "movq (%rbx),%rax" "488b03" "rbx=0x30000" "" "" "" "memory",
  t "extra" "movq (%rbx),%rax" "488b03" "rbx=0x11ffd" "" "" "" "memory",
  t "extra" "movq %rax,(%rbx)" "488903" "rbx=0x11ffd" "" "" "" "memory",
  t "extra" "pushq %rax" "50" "rsp=0x20000" "" "" "" "memory",
  t "extra" "retq" "c3" "rsp=0x21000" "" "" "" "memory",
  t "extra" "movq %rax,(%rbx)" "488903" "rax=0x1122334455667788 rbx=0x10ffd" "" "" "0x10ffd:8=0x1122334455667788" "=",
  t "extra" "movq %rax,(%rbx)" "488903" "rax=0x1122334455667788 rbx=0x400800" "" "" "0x400800:8=0x1122334455667788" "=",
  t "extra" "xchgq %rax,(%rbx)" "488703" "rax=1 rbx=0x10000" "0x10000:8=2" "rax=2" "0x10000:8=1" "=",
  t "extra" "xchgq %rax,(%rbx)" "488703" "rbx=0x30000" "" "" "" "memory",
  t "extra" "bswapw %ax" "660fc8" "rax=0x1234" "" "" "" "skip tooWide",
  t "extra" "cpuid" "0fa2" "" "" "" "" "skip undecodable",
  t "extra" "cmovbq (%rbx),%rax" "480f4203" "rbx=0x30000" "" "" "" "memory" "000000"
-- CASES END
]

/-- The printed text of some instructions. -/
def texts : List (String × String) := [
  ("4801d8", "add.64 rax, rbx"), ("4883c0ff", "add.64 rax, 0xffffffffffffffff"), ("83c0ff", "add.32 eax, 0xffffffff"),
  ("4803448b08", "add.64 rax, [rbx+rcx*4+8]"), ("488b0510000000", "mov.64 rax, [rip+16]"),
  ("488b04cd00100000", "mov.64 rax, [rcx*8+4096]"), ("488b042500000000", "mov.64 rax, [0]"),
  ("48894424f8", "mov.64 [rsp-8], rax"), ("38e3", "cmp.8 bl, ah"), ("408833", "mov.8 [rbx], sil"),
  ("0fb6cc", "movzx.32.8 ecx, ah"), ("0fb703", "movzx.32.16 eax, [rbx]"), ("486303", "movsx.64.32 rax, [rbx]"),
  ("4887d9", "xchg.64 rcx, rbx"), ("4887cb", "xchg.64 rcx, rbx"), ("d1e8", "shr.32 eax, 0x1"),
  ("48d3e0", "shl.64 rax, cl"), ("75fb", "jnz rel=-5"), ("e9fbffffff", "jmp rel=-5"), ("e800010000", "call rel=256"),
  ("c3", "ret"), ("6aff", "push.64 0xffffffffffffffff"), ("50", "push.64 rax"), ("410f95c0", "setnz.8 r8b"),
  ("0f42c1", "cmovc.32 eax, ecx"), ("486bc164", "imul.64 rax, rcx, 0x64"), ("480fafc1", "imul.64 rax, rcx"),
  ("0f180b", "prefetcht0 [rbx]"), ("0f05", "syscall"), ("6605ff00", "add.16 ax, 0xff"), ("450fb7c9", "movzx.32.16 r9d, r9w")]

/-- A small generator with a fixed seed (splitmix64). -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- The state of a case with other flags, other bytes in memory, and other values in the registers that do not hold
an address of a mapped page. -/
def vary (s : State) (seed : UInt64) : State := Id.run do
  let mut g := seed
  let mut r := s.regs
  for i in [0:16] do
    let (v, g') := next g
    g := g'
    if (s.mem.byte? r[i]!).isNone then r := r.set! i (if v % 4 == 0 then v % 256 else v)
  let (v, _) := next g
  return { s with regs := r, flags := Flags.ofIndex (v % 64).toNat, mem := s.mem.map fun p => { p with fill := (v >>> 8).toUInt8 } }

def main (args : List String) : IO UInt32 := do
  let formsFile := args.headD "../notes/FORMS.tsv"
  let mut bad := 0
  let mut good := 0
  -- 1. the table
  for c in cases do
    let k := kraken c.bytes c.start
    let ok := match c.want, k.result with
      | .error r, .notCompared why _ => why.text == r
      | .ok o, .allowed a => a == o && k.length == c.bytes.length
      | _, _ => false
    let ok := ok && (krakenFast c.bytes c.start).result == k.result
    if ok then good := good + 1
    else
      bad := bad + 1
      IO.println s!"FAIL {c.asm} ({hexBytes c.bytes}): {k.decoded}: {k.result.toJson.compress}"
      if let .ok o := c.want then IO.println s!"  want {o.toJson.compress}"
  IO.println s!"table: {good} of {cases.length} cases as expected"
  -- 2. every form has a case
  let forms := ((← IO.FS.lines formsFile).toList.drop 1).filterMap fun l =>
    match l.splitOn "\t" with
    | m :: o :: _ => some s!"{m} {o}"
    | _ => none
  let missing := forms.filter fun f => !cases.any (·.form == f)
  let unknown := cases.filter fun c => c.form != "extra" && !forms.contains c.form
  let ran := forms.filter fun f => cases.any fun c => c.form == f && c.want matches .ok _
  IO.println s!"forms: {forms.length} in FORMS.tsv, {forms.length - missing.length} with a case, {ran.length} with a compared outcome"
  IO.println s!"forms without an outcome: {forms.filter (!ran.contains ·)}"
  bad := bad + missing.length + unknown.length
  -- 3. text
  for (h, want) in texts do
    let k := kraken (bytesOf h.toList) { regs := regs0, rip := 0x400000, flags := flagsOf "000000", mem := [] }
    if k.decoded != some want || 2 * k.length != h.length then
      bad := bad + 1
      IO.println s!"FAIL text {h}: {k.decoded}, {k.length} bytes, want {want}"
  IO.println s!"text: {texts.length} instructions"
  -- 4. the shortcut against the full read-back
  let per := 5
  let mut same := 0
  let mut wrote := 0
  let mut slow := 0
  let mut quick := 0
  let mut n := 0
  for c in cases do
    for j in [0:per] do
      n := n + 1
      let s := vary c.start (UInt64.ofNat (20261229 + n * 1000 + j))
      let t0 ← IO.monoNanosNow
      let a ← IO.lazyPure fun _ => kraken c.bytes s
      let t1 ← IO.monoNanosNow
      let b ← IO.lazyPure fun _ => krakenFast c.bytes s
      let t2 ← IO.monoNanosNow
      slow := slow + (t1 - t0)
      quick := quick + (t2 - t1)
      if a.result == b.result then same := same + 1 else IO.println s!"FAIL shortcut {c.asm}"
      if let .allowed o := a.result then
        if o.nexts.any (!·.core.changed.isEmpty) then wrote := wrote + 1
        if o.nexts.any (!·.core.frameKept) then
          bad := bad + 1
          IO.println s!"FAIL frame {c.asm}"
  IO.println s!"shortcut: equal to the full read-back in {same} of {n} random cases, {wrote} of them change memory"
  bad := bad + (n - same)
  IO.println s!"time for a case with four pages: {slow / n / 1000} us in full, {quick / n / 1000} us with the shortcut"
  -- 5. planted errors in memory: a stray byte, a byte mapped, a byte unmapped
  let l := KrakenSide.load (pages [(0x10007, 3)])
  let quiet := KrakenSide.readBack l l.dmem == ([], true)
  let stray := KrakenSide.readBack l (l.dmem.insert 0x11abc#64 9) == ([(0x11abc, 9)], true)
  let more := !(KrakenSide.readBack l (l.dmem.insert 0x12000#64 0)).2
  let less := !(KrakenSide.readBack l (l.dmem.erase 0x10000#64)).2
  let swap := !(KrakenSide.readBack l ((l.dmem.erase 0x10000#64).insert 0x12000#64 0)).2
  let planted := [quiet, stray, more, less, swap]
  IO.println s!"memory read-back: {planted.count true} of {planted.length} checks as expected"
  bad := bad + planted.count false
  -- 6. a state outside the rules
  let addq := bytesOf "4801d8".toList
  let s : State := { regs := regs0, rip := 0x400000, flags := flagsOf "000000", mem := pages [] }
  let outside := [{ s with df := true }, { s with mem := s.mem ++ s.mem }].all fun s : State =>
    (kraken addq s).result matches .notCompared .outsideRules _
  if !outside then
    bad := bad + 1
    IO.println "FAIL outside the rules"
  IO.println (if bad == 0 then "PASS" else s!"FAIL: {bad}")
  return if bad == 0 then 0 else 1
