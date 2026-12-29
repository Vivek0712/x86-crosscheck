"""third_decoder.py DOPPIO_BINARY   LLVM's disassembler (objdump) as a third reader of every instruction: address, length and mnemonic,
registers, immediates and displacements against the text of results/decode_all.jsonl.gz."""
import collections, gzip, json, pathlib, re, subprocess, sys
W = pathlib.Path(__file__).resolve().parent.parent
out = subprocess.run(['objdump','-d','--x86-asm-syntax=intel',sys.argv[1]], capture_output=True, text=True).stdout
llvm = {}
for l in out.splitlines():
    m = re.match(r'\s*([0-9a-f]+): ((?:[0-9a-f]{2}[ \t])+)\s*(.*)', l)
    if m: llvm[int(m[1],16)] = [re.sub(r'\s','',m[2]), re.sub(r'\s+',' ',m[3].split('#')[0].split('<')[0]).strip()]
ours = {}
for l in gzip.open(W/'results/decode_all.jsonl.gz','rt'):
    r = json.loads(l)
    if r['dialect']=='intel': ours[int(r['address'],16)] = r
print('llvm', len(llvm), 'ours', len(ours), 'addresses in one only', len(set(llvm)^set(ours)))
SAME = {'c':'b','nc':'ae','z':'e','nz':'ne'}
bad = collections.Counter(); ex = {}
def nums(t): # all numbers modulo 2^64, small register digits removed
    t = re.sub(r'\b(r\d+[dwb]?)\b','',t)
    return sorted(int(x,16 if x.startswith('0x') else 10) for x in re.findall(r'\b(?:0x[0-9a-f]+|\d+)\b', t))
REG = re.compile(r'\b(?:r(?:1[0-5]|[89])[dwb]?|[re]?(?:ax|bx|cx|dx|si|di|bp|sp)|[abcd][lh]|(?:si|di|bp|sp)l)\b')
for a, r in sorted(ours.items()):
    if a not in llvm: bad['missing']+=1; continue
    b, t = llvm[a]; o = r['doppio']; why=[]
    if b != r['bytes']: why.append('bytes/length')
    head, _, rest = o.partition(' '); mn = head.split('.')[0]; w = head.split('.')[1:] 
    lm, _, lr = t.partition(' ')
    exp = {'jz':'je','jnz':'jne','jc':'jb','jnc':'jae'}.get(mn, mn)
    for p in ('cmov','set'):
        if mn.startswith(p): exp = p + SAME.get(mn[len(p):], mn[len(p):])
    if mn=='movsx': exp='movsxd'
    if mn=='mov' and lm=='movabs': exp='movabs'
    if exp != lm: why.append(f'mnemonic {exp} {lm}')
    x, y = REG.findall(rest), REG.findall(lr)
    if mn in ('shl','shr','sar'): pass
    if (sorted(x)!=sorted(y)) if mn in('xchg','test') else (x!=y): why.append('registers')
    if 'rel=' in rest:
        if int(rest[4:]) + a + r['doppio_length'] != int(lr.split()[0],16): why.append('target')
    else:
        # numbers: ours prints immediates at the operand width in hex, displacements signed decimal
        bits = int(w[0]) if w else 64
        def norm(s):
            res=[]
            for sign, z in re.findall(r'([-+] ?)?\b(0x[0-9a-f]+|\d+)\b', re.sub(r'\br\d+[dwb]?\b','R',s)):
                v=int(z,16 if z.startswith('0x') else 10); v = -v if sign.strip()=='-' else v
                res.append(v % 2**64 % 2**(bits if ('[' not in s) else 64))
            return res
        so = re.sub(r'\[[^]]*\]','',rest); sl = re.sub(r'\[[^]]*\]','',lr)
        mo = re.findall(r'\[[^]]*\]',rest); ml = re.findall(r'\[[^]]*\]',lr)
        if mn in('shl','shr','sar') and norm(so)==[1] and norm(sl)==[]: pass
        elif norm(so)!=norm(sl): why.append(f'immediate')
        z = lambda l: [v for v in (norm(l[0]) if l else []) if v not in (0,1)]
        if z(mo)!=z(ml): why.append('displacement or scale')
        if mo and 'lea' != mn and not mn.startswith('prefetch'):
            size = {'byte':8,'word':16,'dword':32,'qword':64}.get(lr.split(' ptr')[0].split()[-1]); 
            if size != int(w[-1]): why.append(f'memory width {size} {w}')
    for y in why:
        bad[y]+=1; ex.setdefault(y,(hex(a),r['bytes'],o,t))
print('differences by kind', dict(bad))
for k,v in ex.items(): print(k,v)
