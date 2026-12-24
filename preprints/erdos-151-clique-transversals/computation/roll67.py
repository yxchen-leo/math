"""Degree-ten rollback: measurements of possible residual stars."""
from verify68rows import *
from links import canonical
import json
def stars(g,rr=4):
    F=(1<<len(g))-1
    for i,P in enumerate(g):
        if P.bit_count()!=rr or any(g[x]&P for x in bits(P)):continue
        rest=tuple(bits(F&~P&~(1<<i)))
        s=tuple(sum((g[x]>>j&1)<<k for k,j in enumerate(rest)) for x in rest)
        t=canonical(s)
        if t not in small_graphs(len(t),rr-1):continue
        if any(not g[x]&P for x in rest):continue
        if len(rest)>rr and sum((g[z]&P).bit_count() for z in rest)<2*len(rest)-rr:continue
        yield i,t
def stat(m):
    counter=Counter()
    st=monotonic()
    collection=defaultdict(Counter)
    results=[]
    for g in small_graphs(m+5,4):
        S=list(stars(g))
        if not S:continue
        counter['graphs']+=1
        d=sum(map(int.bit_count,g))
        C=costs(g,4)
        score,vec=cap(4,C,4*len(g)-d)
        top=274+4*len(g)+score
        counter['simple',top]+=1
        results.append([g,d,C,S])
        for i,t in S:
            collection[t][top]+=1
    for t,c in collection.items():print('base',m,t,sum(map(int.bit_count,t)),sorted(c.items(),reverse=True),flush=True)
    print('DONE',m,counter,round(monotonic()-st,2),flush=True)
    json.dump(results,open('star'+str(m)+'.json','w'))
if __name__=='__main__':
    import sys
    for m in sys.argv[1:]:stat(int(m))
