"""own_cases.py [N] > cases.jsonl   the reviewer's own cases. Nothing is shared with compare/, planted/ or cpu/: the instructions are
written as assembly and encoded by clang; values are sparse, dense or near powers of two; every memory state is one of a few layouts."""
import json, pathlib, random, re, subprocess, sys, tempfile
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
r = random.Random("reviewer-7")
M = 2**64-1
R = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
W = {'b':['%al','%cl','%ah','%dh','%r9b','%sil'],'w':['%ax','%r8w','%dx'],'l':['%eax','%ecx','%r13d','%ebp','%r8d'],'q':['%rax','%rcx','%rdx','%rsp','%r12','%rbx']}
I = {'b':[0,1,-1,-128,127,0x55],'w':[0,1,-1,-128,-32768,0x7fff],'l':[0,1,-1,-128,-2**31,0x7fffffff],'q':[0,1,-1,-128,-2**31,0x7fffffff]}
ADDR = ['(%rsi)','8(%rsi)','-128(%rsi)','(%rsi,%rdi)','-64(%rsi,%rdi,8)','(,%rsi)','(%rsi,%rsi)','(%rsp)','-8(%rsp)','8(%rsp,%rdi,4)']
asm = []
def add(form, text): asm.append((form, text))
pick = lambda l, k: r.sample(l, min(k, len(l)))
for op in 'add adc sub sbb and or xor cmp test'.split():
    for s in 'bwlq':
        if s in 'bw' and op in ('adc','sbb'): continue
        for d in pick(W[s],3):
            for i in pick(I[s],3): add('alu ri', f'{op}{s} ${i}, {d}')
            for q in pick(W[s],2):
                if s=='b' and ('h' in d+q) and any(x in d+q for x in('r9b','sil')): continue
                add('alu rr', f'{op}{s} {q}, {d}')
        for a in pick(ADDR,3):
            q = r.choice(W[s]) if s!='b' else '%al'
            if op!='test': add('alu mr', f'{op}{s} {a}, {q}')
            add('alu rm', f'{op}{s} {q}, {a}')
            add('alu im', f'{op}{s} ${r.choice(I[s])}, {a}')
for s in 'lq':
    for op in ('shl','shr','sar'):
        for d in W[s]:
            add('shift cl', f'{op}{s} %cl, {d}'); add('shift 1', f'{op}{s} {d}')
            for k in pick([0,1,2,31,32,33,63,64,65,255],3): add('shift imm', f'{op}{s} ${k}, {d}')
    for op in ('inc','dec','neg','not','mul','div'):
        for d in W[s]: add(op, f'{op}{s} {d}')
        add(op+' m', f'{op}{s} {r.choice(ADDR)}')
    for d in W[s]:
        q = r.choice(W[s]); add('imul2', f'imul{s} {q}, {d}'); add('imul3', f'imul{s} ${r.choice(I[s])}, {q}, {d}'); add('bsr', f'bsr{s} {q}, {d}')
        if d!='%rsp' : add('bswap', f'bswap{s} {d}')
        add('cmov', f'cmov{r.choice("a ae b e ne g le s".split())}{s} {q}, {d}'); add('mov rr', f'mov{s} {q}, {d}'); add('lea', f'lea{s} {r.choice(ADDR)}, {d}')
        add('imul m', f'imul{s} {r.choice(ADDR)}, {d}'); add('imul im', f'imul{s} ${r.choice(I[s])}, {r.choice(ADDR)}, {d}')
        add('cmov m', f'cmov{r.choice("a ae b e ne g le s".split())}{s} {r.choice(ADDR)}, {d}')
        add('mov mr', f'mov{s} {r.choice(ADDR)}, {d}'); add('mov rm', f'mov{s} {d}, {r.choice(ADDR)}')
for a in ADDR:
    for t in (f'movslq {a}, %rsi', f'movzbl {a}, %esi', f'movzwl {a}, %ebp', f'pushq {a}', f'movw %ax, {a}', f'movb %dh, {a}', f'movw $-2, {a}',
              f'movq $-2147483648, {a}', f'movl $-1, {a}', f'movb $-1, {a}', f'prefetcht0 {a}', f'mulq {a}', f'divq {a}'): add('mem', t)
for q in ['%rax','%rsp','%rbp','%r12','%r13']: add('push', f'pushq {q}'); add('pop', f'popq {q}')
for i in (0,-1,127,-128): add('push', f'pushq ${i}')
for t in ('retq','xchgq %rax, %rcx','xchgq %rsp, %rbx','xchgq %rdx, %rdx','setb %ah','sete %sil','setne %r9b','movzbl %ah, %ecx','movzbl %sil, %eax','movzwl %dx, %edx',
          'movabsq $0x8000000000000001, %r13','leaq 0x7ffffff0(%rip), %rax','movq -16(%rip), %rax','cmpq 0x100(%rip), %rcx'): add('other', t)
src = '\n'.join(t for _, t in asm)
d = tempfile.mkdtemp()
pathlib.Path(d,'a.s').write_text(src+'\n')
subprocess.run(['clang','-target','x86_64-unknown-linux-gnu','-c',d+'/a.s','-o',d+'/a.o'],check=True)
out = subprocess.run(['objdump','-d',d+'/a.o'],capture_output=True,text=True).stdout
code = [m[1].replace(' ','').strip() for m in re.finditer(r'^\s*[0-9a-f]+: ((?:[0-9a-f]{2}[ \t])+)', out, re.M)]
assert len(code)==len(asm), (len(code),len(asm))
JUMPS = [('jmp','eb05'),('jmp','ebfe'),('jmp','e900000080'),('call','e8ffffff7f'),('call','e8fbffffff'),('call','e800000000')] + \
        [('jcc','%02x80'%(0x70+k)) for k in range(16)] + [('jcc','0f%02xffffff7f'%(0x80+k)) for k in range(16)]
allc = [(f,t,c) for (f,t),c in zip(asm,code)] + [(f,f,c) for f,c in JUMPS]
def value():
    k = r.randrange(7)
    if k==0: return 0
    if k==1: return (2**r.randrange(65)+r.randrange(-2,3))&M
    if k==2: return (sum(1<<r.randrange(64) for _ in range(3)))&M
    if k==3: return M ^ (1<<r.randrange(64)) ^ (1<<r.randrange(64))
    if k==4: return r.getrandbits(32)<<32 | r.choice([0,1,0x80000000,0xffffffff])
    if k==5: return (-r.randrange(300))&M
    return r.getrandbits(64)
n = 0
for f,t,c in allc:
    for _ in range(N):
        regs = {x:value() for x in R}
        base = r.choice([0x10000,0x7fffffffd000,0x5555_0000_0000,0x123456000])
        off = r.choice([128,1024+r.randrange(64),4096-r.randrange(1,9),2048-r.randrange(9),4096,64*r.randrange(3,60)-r.randrange(1,8)])
        regs['rsi'] = base+off; regs['rdi'] = r.choice([0,1,-1&M,8,-8&M,3])
        if '(,%rsi' in t: regs['rsi']&=0xffffffffffff
        if '(%rsi,%rsi)' in t: regs['rsi'] = (base+off)//2
        regs['rsp'] = base + r.choice([2048,2056,4096+8,2051, 8, 4096-4, off])   # may overlap the operand
        two = r.random()<.7
        pages = [{"base":hex(base),"perm":"rw-","fill":r.choice([0,255,0x80,r.randrange(256)]),"over":[[hex(base+k),r.randrange(256)] for k in r.sample(range(4096),40)]}]
        if two: pages.append({"base":hex(base+4096),"perm":"rw-","fill":r.randrange(256)})
        rip = r.choice([0x401000,0x20000000,base+0x100000,0x7ffffffeff00 if len(c)<=4 else 0x700000000000])
        if 'rip' in t: pages.append({"base":hex((rip+(0x7ffffff0 if 'lea' in t else 0 if 'movq' in t else 0x100))&~0xfff),"perm":"rw-","fill":77})
        if 'retq'==t:                                   # a canonical return address on the stack where mapped
            ra = r.choice([0,0x401234,2**47-1]); p0=pages[0]; p0['over']=[]
            for k in range(8):
                if regs['rsp']+k < base+4096: p0['over'].append([hex(regs['rsp']+k),ra>>8*k&255])
            if two: pages[1]['fill']=0
        n += 1
        print(json.dumps({"form":f,"stratum":"review","seed":7,"case":n,"bytes":c,"state":{"regs":{k:hex(v) for k,v in regs.items()},"rip":hex(rip),"flags":r.randrange(64),"mem":pages}}))
print(n,'cases,',len(set(c for _,_,c in allc)),'encodings',file=sys.stderr)
