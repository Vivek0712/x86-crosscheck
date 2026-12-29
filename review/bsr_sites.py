"""Every bsr of the binary: the straight-line code before it, sorted by the reason why the source is not zero.
A site is only given a reason if no direct jump or call in the binary enters the window between the reason and the bsr."""
import gzip, json, collections, pathlib, re
W = pathlib.Path(__file__).resolve().parent.parent
ins = []
for l in gzip.open(W/'results/decode_all.jsonl.gz', 'rt'):
    r = json.loads(l)
    if r['dialect'] == 'intel': ins.append((int(r['address'],16), r['doppio'], r['doppio_length']))
targets = collections.Counter()
for a,t,n in ins:
    m = re.search(r'rel=(-?\d+)', t)
    if m: targets[a+n+int(m[1])] += 1
R64='rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split()
def reg(x):
    x=x.strip()
    if x in R64: return x
    if x.startswith('e') and 'r'+x[1:] in R64: return 'r'+x[1:]
    if x.endswith('d') and x[:-1] in R64: return x[:-1]
    return None
res = collections.defaultdict(list)
for k,(a,t,n) in enumerate(ins):
    if not t.startswith('bsr.'): continue
    src = reg(t.split(', ')[1]); w=t[4:6]
    why=None; j=k-1; entered = targets[a]
    texts=[]
    window=[]
    while j>k-14:
        p=ins[j]; window.append(p[1])
        if entered: why='jump enters: look by hand'; break
        op=p[1].split(' ')[0]; args=p[1].split(' ',1)[1] if ' ' in p[1] else ''
        dst=reg(args.split(',')[0]) if args else None
        if op=='or.64' and dst==src and re.search(r', 0x', args): why='or with a constant that is not zero'; break
        if op=='jz' or op.startswith('jz'):
            q=ins[j-1]
            # skip test of another register and its je: flags of the je are those of the instruction just before
            qa=q[1].split(' ',1)[1]
            if q[1].startswith(('and.','test.')) and reg(qa.split(',')[0])==src and not targets[p[0]]: why='falls through je after '+q[1].split('.')[0]+' of the source'; break
        elif op.startswith('j') or op in('call','ret'): why='other jump before: look by hand'; break
        if op=='bswap.'+w and dst==src: pass
        elif op=='dec.64' and dst==src:
            c=[x[1] for x in ins[j-4:j]]
            # mov ecx,1; shl rcx,k; cmp rax,rcx; cmovc rax,rcx; dec rax
            s=re.match(r'shl.64 (\w+), 0x(\w+)',c[1]); 
            if c[0].startswith('mov.32') and c[0].endswith('0x1') and s and c[2]==f'cmp.64 {src}, {s[1]}' and c[3]==f'cmovc.64 {src}, {s[1]}' and int(s[2],16)>=1 and not any(targets[x[0]] for x in ins[j-3:j+1]): why='max(x, 2^k) - 1 with k >= 1'
            else: why='dec: look by hand'
            break
        elif op.startswith('cmovc.64') and dst==src:
            c=[x[1] for x in ins[j-3:j]]; why='max(x, 2^k): '+' ; '.join(c); break
        elif dst==src and op.split('.')[0] not in ('cmp','test','push'): why='written before: look by hand'; break
        entered = targets[p[0]]
        j-=1
    res[(w,why)].append((hex(a),t,list(reversed(window))[-14:]))
for (w,why),l in sorted(res.items(), key=lambda x:(x[0][0],-len(x[1]))):
    print(f'bsr.{w}  {len(l):3}  {why}')
    if 'hand' in str(why) or why is None or w=='32':
        for x in l: print('        ',x[0],' ; '.join(x[2]),' ; ',x[1])
print(sum(map(len,res.values())))
