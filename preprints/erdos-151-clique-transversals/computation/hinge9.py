from verify68rows import *
import json
from pathlib import Path
@cache
def cases(m):
    result=[]
    for fn in sorted(Path().glob('superdom%d_*.jsonl'%m)):
        for g,d,C,P,Q in map(json.loads,open(fn)):
            for v in {tuple(u[2])for u in Q}:
                result.append((tuple(g),d,tuple(C),v))
    return result
def union(Z):
    s=0
    for a in Z:s|=a
    return s
def scores(g):
    m=len(g)
    F=(1<<m)-1
    Z=set()
    for i,k in enumerate(alphatable(g)):
        if k==i.bit_count():
            Z.add(F&~union(g[v]for v in bits(i)))
    return tuple(t for t in Z if all(t==h or t&h!=h for h in Z))
def extra(g,d,C,v):
    m=len(g);F=(1<<m)-1
    maxe=4*m-d-sum(C[j-1]for j in v)
    b=v.count(5);a=v.count(4)
    A,B,C3=[tops(g,t,maxe+C[t-1]) if t in v else ()for t in [5,4,3]]
    miss=scores(g)
    room=tuple(4-v.bit_count()for v in g)
    table=powers(g,A,room)
    checks=Counter()
    @lru_cache(100000)
    def go(c,q,start,h,z,y):
        if not table(b,h):return -50
        if not (c+q):
            best=-50
            for u in miss:
                r=tuple(t-((u&~y)>>i&1) for i,t in enumerate(h))
                if table(b,r):best=max(best,sum(r)-b*C[4])
            return best
        Y=C3 if c else B
        best=-50
        for i in range(start,len(Y)):
            k,t,_=Y[i]
            if any(u>p for u,p in zip(k,h)):continue
            r=tuple(p-u for u,p in zip(k,h))
            val=go(max(c-1,0),q-(c==0),0 if c==1 else i,r,z|t,y|(z&t))
            best=max(best,val)
        return best
    return (maxe,go(v.count(3),a,0,room,0,0),len(A),len(B),len(C3))
if __name__=='__main__':
 for m in (8,9):
    for i,(g,d,C,v) in enumerate(cases(m)):
        print(m,i,d,v.count(5),extra(g,d,C,v),flush=True)
