"""K4-free row graph with at most one marked edge in any triangle."""
from itertools import combinations
from collections import Counter
from links import canonical,independent,bits
from functools import cache
from time import monotonic
from pathlib import Path
import json
def masks(g,r):
    # positive clauses for all triangle-free sets, marked pairs on triangles only.
    n=len(g)
    free=[]
    miss=[0]*n
    for i,a in enumerate(g):
        for j in bits(a):
            if not g[j]&a:miss[i]|=1<<j
    L={}
    def ix(a,b):
        return 1<<L.setdefault((min(a,b),max(a,b)),len(L))
    def extend(m,can,block,k):
        if not k:free.append(block);return block!=0
        while can.bit_count()>=k:
            i=can.bit_length()-1
            can^=1<<i
            old=can&~miss[i];b=block
            for j in bits(g[i]&m):
                old&=~g[j];b|=ix(i,j)
            if not extend(m|1<<i,old,b,k-1):return False
        return True
    if not extend(0,(1<<n)-1,0,r+1):return None
    if not free:return []
    C=[0]*len(L)
    for (i,j),t in L.items():
        for k in bits(g[i]&g[j]):
            for e in ((min(i,k),max(i,k)),(min(j,k),max(j,k))):
                if e in L:C[t]|=1<<L[e]
    free=sorted(set(free),key=int.bit_count)
    order=list(L)
    def rec(direct,out):
        v=0
        for p in free:
            if direct&p:continue
            mask=p&~out
            if not mask:return None
            if not v or mask.bit_count()<v.bit_count():
                v=mask
                if not v&(v-1):break
        if not v:return [order[x]for x in bits(direct)]
        for i in bits(v):
            y=rec(direct|(1<<i),out|C[i])
            if y is not None:return y
        return None
    return rec(0,0)
@cache
def allm(n,r):
    if n==1:return [(0,)]
    if n<=r and n>4:raise NotImplementedError()
    p=Path('marked%d_%d.json'%(r,n))
    if p.exists():return [tuple(t)for t in json.load(p.open())]
    bg=monotonic()
    st=Counter()
    out=set()
    for g in allm(n-1,r):
        deg=[a.bit_count()for a in g]
        # Minimum degree <= r when some contact has no conflict in its neighborhood.
        for d in range(max(0,n-1-[0,2,5,8][r-1]),min(r,min(deg)+1)+1):
            need=sum(1<<i for i,w in enumerate(deg) if w<d)
            if need.bit_count()>d:continue
            opts=[i for i,t in enumerate(deg) if t>=d]
            for s in combinations(opts,d-need.bit_count()):
                m=need|sum(1<<x for x in s)
                if any(not independent(g,m&g[x])for x in bits(m)):continue
                h=tuple(t|((m>>i&1)<<(n-1)) for i,t in enumerate(g))+(m,)
                st[0]+=1
                if masks(h,r) is None:continue
                st[1]+=1
                out.add(canonical(h))
    out=sorted(out)
    print(r,n,len(out),st,Counter(sum(map(int.bit_count,g))//2 for g in out),round(monotonic()-bg,2),flush=True)
    json.dump(out,p.open('w'))
    return out
if __name__=='__main__':
    import sys
    for r in map(int,sys.argv[1:]):allm([0,3,6,9,14][r],r)
