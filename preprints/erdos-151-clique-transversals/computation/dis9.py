from wave9 import *
from itertools import combinations
@cache
def feat(g,i):
    t=g[i].bit_count()
    if t==2:return 0
    if any(g[a]==g[b] and g[a].bit_count()==2 for a,b in combinations(bits(g[i]),2)) and t==3:return 1
    for a,b in combinations(bits(g[i]),2):
        if reach(g,i,(1<<a)|(1<<b)).bit_count()+2<len(g):return 1
    return 0
def extra(g,H,x,M):
    J=list(bits(g[x]))
    C=[]
    for W,y,z,d in laws(g)[x]:
        D=sum(a for a in cones(g,W) if a&~H)
        cond=tuple(survive_mask(g[a].bit_count(),(g[a]&W).bit_count()) if (D>>a&1 and
                    (M>>a&1 or (g[a]&~W)==0 or (g[a]&W).bit_count()!=2)) else 0 for a in J)
        C.append((J.index(y),-1 if z==-1 else J.index(z),d,condensed(g,W,x),condensed(g,D,x),cond))
    return tuple(C)
@cache
def allow(n,c,d,checks):
    return any(feat(h,i)<=d for h,i,p in cut2(n,c[0],c[1],checks))
@cache
def loc(g,H,x):
    L=set()
    for W,y,z,d in laws(g)[x]:
        D=sum(a for a in cones(g,W) if a&~H)
        L|={u for u in bits(g[x]&D) if g[u]&~W and (g[u]&W).bit_count()==2}
    if g[x].bit_count()>=3:L.add(x)
    n=len(g)
    good=[]
    for d in range(len(L)+1):
        for J in combinations(sorted(L),d):
            m=sum(1<<i for i in J)
            if any(a&m==a for a in good):continue
            if allow(n,(g[x].bit_count(),H>>x&1),m>>x&1,extra(g,H,x,m)):good.append(m)
    return tuple(good)
def goodM(g,H):
    opts={0}
    for x in range(len(g)):
        v=loc(g,H,x)
        if 0 in v:continue
        B=[]
        for m in sorted({a|b for a in opts for b in v},key=int.bit_count):
            if not any(u&m==u for u in B):B.append(m)
        opts=B
    return opts

def feature(g,H,M):
    deg=[r.bit_count()for r in g]
    return tuple(sum((mask>>i)&1 for i in range(len(g)) if deg[i]==d) for mask,r in [(H,[2,3,4]),(M,[3,4])]for d in r)

def supply(g):
    return feature(g,sum(1<<x for x in range(len(g))if touch(g,x)[0]),sum(1<<x for x in range(len(g))if feat(g,x)))

def scorelist(j,g):
    s=supply(g)
    X={feature(g,H,M) for H in masks(g) for M in goodM(g,H)}
    a=[x for x in sorted(X) if not any(y!=x and all(e<=f for e,f in zip(y,x)) for y in X)]
    return s,a
def dump():
    pts=[]
    start=monotonic()
    for i,g in enumerate(ALL):
        n=len(g)
        s,a=scorelist(i,g)
        e=sum(map(int.bit_count,g))-3*n
        pts.append((i,e,s,a))
        print(i,e,s,a,round(monotonic()-start,1),flush=True)
    json.dump(pts,open('dis9.json','w'))
if __name__=='__main__':dump()
