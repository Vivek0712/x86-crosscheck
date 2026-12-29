"""bsr_rules.py DOPPIO   which files of Doppio's proof can see each of the two rules for bsr, and which files hold bsr code."""
import pathlib, re, sys
D = pathlib.Path(sys.argv[1]); files = {}
for p in D.rglob('*.lean'):
    if '.lake' in p.parts: continue
    r = p.relative_to(D); files['.'.join(r.with_suffix('').parts)] = p
text = {m: p.read_text() for m, p in files.items()}
imp = {m: [x for x in re.findall(r'^(?:public )?(?:meta )?import (?:all )?([\w.]+)', t, re.M) if x in files] for m, t in text.items()}
memo = {}
def closure(m):
    if m not in memo:
        memo[m] = set(); seen = {m}; todo = [m]
        while todo:
            for x in imp[todo.pop()]:
                if x not in seen: seen.add(x); todo.append(x)
        memo[m] = seen
    return memo[m]
code = [m for m, t in text.items() if re.search(r'\bbsr[lq]\s+%', t)]
print('files with bsr in program text, and the rules they can see:')
for m in sorted(code):
    c = closure(m); print('  ', m, 'zero-case rule' if 'X86WP.Rules.Gap.Bits' in c else '-', 'nonzero rule' if 'ConLecheX86.Isa.Bits' in c else '-')
print('Lean files that see the rule with a zero case (X86WP.Rules.Gap.Bits), outside X86WP:')
see = sorted(m for m in files if m.startswith('ConLecheX86') and 'X86WP.Rules.Gap.Bits' in closure(m))
print('  ', len(see)); 
for m in see:
    if any(x in text[m] for x in ('xrun','xstep')): print('   runs code:', m)
