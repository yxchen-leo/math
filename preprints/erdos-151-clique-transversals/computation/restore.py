"""Test a coloring of F-v-S by restoring neighbors S in arbitrary order.
We keep the set of possible colorings of the remaining rim. If x in S
has at most seven remaining neighbors, restoring it must be possible,
and every assignment of its spokes must survive the test at S minus x.
"""
from bubble import *
from tristar import choices

@lru_cache(None)
def place(h,targets,left):
    order=targets+tuple(bits(left & ~sum(1<<x for x in targets)))
    g=tuple(sum(1<<j for j,b in enumerate(order) if h[a]>>b&1) for a in order)
    return antichain(choices((len(targets),0,g)))

@lru_cache(None)
def all_high(c,k):
    out=[]
    for g in classes(9):
        if sum(map(int.bit_count,g))>28:continue
        for i in range(len(g)):
            if g[i].bit_count()!=c:continue
            for t in permutations(bits(g[i]),k):
                left=511^(1<<i)^(g[i]^sum(1<<j for j in t))
                out.extend(place(g,t,left))
    return antichain(out)

@lru_cache(None)
def lowtypes(g,w,x):
    out=set()
    for b in lowopts(g,w,x):
        h=G8[b]
        for i in range(8):
            if g[x].bit_count()!=h[i].bit_count():continue
            for p in permutations(bits(h[i])):
                if not compatible(g,x,h,i,p):continue
                d=dict(zip(p,bits(g[x])))
                if all(works(g,w,x,d[y],sum(1<<d[z] for z in bits(P))) for y,P in rigid_cases(b,i)):
                    out.add((b,i,p))
    return tuple(sorted(out))

@lru_cache(None)
def pack(g,w,x,T):
    c=g[x].bit_count()
    assert not (g[x]&T)!=T
    if w[x]:
        if w[x]==1:return all_high(c,T.bit_count())
        return tuple(1<<i for i in range(1<<T.bit_count()))
    out=[]
    for b,i,p in lowtypes(g,w,x):
        h=G8[b]
        targets=tuple(y for j,y in zip(bits(g[x]),p) if T>>j&1)
        left=255^(1<<i)^(h[i]^sum(1<<j for j in targets))
        out.extend(place(h,targets,left))
    return antichain(out)

@lru_cache(None)
def rimset(g,S):
    return sum(1<<k for k,(i,j) in enumerate(edges(g)) if not (S>>i|S>>j)&1)

def check(g,w,trace=False):
    n=len(g)
    A=[None]*(1<<n)
    A[0]=set(bad_colors(g))
    for S in range(1,1<<n):
        m=rimset(g,S)
        for x in bits(S):
            if (g[x]&S).bit_count()<w[x]:continue
            small=S^(1<<x)
            if A[small] is None:continue
            T=g[x]&~S
            ps=pack(g,w,x,T)
            um=rimset(g,small)^m
            if not T:extension=A[small]
            else:
                D={}
                positions=list(bits(um))
                for t in A[small]:
                    r=t&m
                    a=sum(1<<i for i,p in enumerate(positions) if t>>p&1)
                    D[r]=D.get(r,0)|(1<<a)
                extension={r for r,k in D.items() if any(k&p==p for p in ps)}
            if A[S] is None:A[S]=extension
            else:A[S]=A[S]&extension
            if not A[S]:
                if trace:print('failure at',list(bits(S)),x,T,ps,flush=True)
                return False
        if A[S] is not None:
            if trace and S.bit_count()<3:print('size',list(bits(S)),len(A[S]))
            allowed=A[S]
            for z in (0,):
                A[z]={p for p in A[z] if p&m in allowed}
                if not A[z]:return False
    return True

if __name__=='__main__':
    for n in [int(k) for k in sys.argv[1:]] or [9]:
        for a,g in enumerate(classes(n)):
            if n==9 and sum(map(int.bit_count,g))!=28:continue
            ws=minbudget(g,3,True)
            validws=[w for w in ws if check(g,w)]
            print(n,a,len(ws),len(validws),validws[:1],flush=True)

