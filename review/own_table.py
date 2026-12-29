import collections, json, sys
c=collections.Counter(); ex={}; dis=collections.Counter(); undec=collections.Counter()
for l in open(sys.argv[1]):
    r=json.loads(l); 
    if 'error' in r: print(r); continue
    g=r['group']; fb='both-fault' in r['tags']
    c[r['profile'],g,'both-fault' if fb else r['why'] or '-']+=1
    if g not in('same',):
        k=(r['profile'],g,(r['ktext'] or '?').split(' ')[0], r['why'], tuple(t for t in r['tags'] if t!='shape-fixed')); dis[k]+=1; ex.setdefault(k,(r['bytes'],r['ktext'],r['rtext'],r['kraken'].get('faults'),r['rattle'].get('faults')))
    if r['ktext']!=r['rtext']: undec[r['bytes'],r['ktext'],r['rtext']]+=1
for k,v in sorted(c.items()): print(v,*k)
print('--- every kind that is not same')
for k,v in sorted(dis.items(), key=str): print(v,k,ex[k])
print('--- texts that differ'); 
for k,v in undec.items(): print(v,k)
