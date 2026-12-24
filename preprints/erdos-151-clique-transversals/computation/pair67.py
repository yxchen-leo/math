from roll67 import *
from itertools import product
@cache
def independent_rows(g):
    A=alphatable(g)
    return [(i,t) for i,t in enumerate(A) if t==i.bit_count()]
def union(z):
    r=0
    for t in z:r|=t
    return r
def prep(g,X,Y,extra=False):
    # X, Y: 4 rows each, column incidence masks in g.
    # A 4x4 edge matrix XY must make alpha(g+X+Y)<=5.
    cond=[0]*16
    for rows,r in independent_rows(g):
        a=sum(1<<k for k,u in enumerate(X) if not u&rows)
        b=sum(1<<k for k,u in enumerate(Y) if not u&rows)
        for i in range(16):
            if i&~a:continue
            q=r+i.bit_count()+b.bit_count()-5
            if q>0:cond[i]|=sum(1<<t for t in range(16)if (t&b).bit_count()<q)
    return cond

def pairmat(g,X,Y,cap=99,extra=False):
    cond=prep(g,X,Y)
    allowed=[sorted([m for m in range(16) if not (cond[1<<x]>>m&1)
                      and m.bit_count()<=4-X[x].bit_count()
                      and all(not X[x]&Y[y]for y in bits(m))],key=int.bit_count) for x in range(4)]
    XtoY=[0]*16
    def go(i,used,L,edges):
        if i==4:
            yield tuple(XtoY[1<<i]for i in range(4))
            return
        many=1<<i
        for m in allowed[i]:
            n=edges+m.bit_count()
            u=used+max(0,m.bit_count()-1)+(XtoY[many-1]&m).bit_count()
            if u>cap:continue
            new=[a+(m>>k&1)for k,a in enumerate(L)]
            if any(a+Y[k].bit_count()>4 for k,a in enumerate(new)):continue
            for z in range(many):
                M=z|many
                XtoY[M]=v=XtoY[z]|m
                if (cond[M]>>v)&1:break
            else:
                if extra and 4-v.bit_count()>4-i-1:continue
                yield from go(i+1,u,new,n)
    yield from go(0,0,[0]*4,0)
def pairsum(M):
    return 2*sum(map(int.bit_count,M))-union(M).bit_count()-sum(bool(t) for t in M)
def compare(m):
    for g in small_graphs(m,3):
        d=sum(map(int.bit_count,g));cost=costs(g,3);hi=304+4*m+cap(3,cost,3*m-d)[0]
        if hi<396:continue
        cs=[c for v,c in enumeratecolumns(g,3,4,m-4)]
        C=Counter()
        for i,X in enumerate(cs):
            for Y in cs[:i+1]:
                C[next((k for k in range(5) if next(pairmat(g,X,Y,cap=k),None)),5)]+=1
        print(m,g,len(cs),C,flush=True)
if __name__=='__main__':
    for m in range(4,8):compare(m)
