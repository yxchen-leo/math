"""Low-degree path obstructions from pairs forced on an eight-vertex rim."""
from propagate import *
@lru_cache(None)
def rigid_cases(a,i):
    g=G8[a]
    es=edges(g)
    out=[]
    for r,s,b in rigid(g):
        for m,n in ((r,s),(s,r)):
            if i in es[m] and i not in es[n]:
                y=next(x for x in es[m] if x!=i)
                H=(sum(1<<x for x in es[n])&g[i])|(1<<y)
                out.append((y,H))
    return tuple(sorted(set(out)))

def compatible(g,v,h,x,phi):
    D=g[v].bit_count()
    if h[x].bit_count()!=D:return False
    def inc(u,t):
        return all(m&n and (m|n)!=((1<<D)-1) for m in bits(u) for n in bits(t))
    adj=list(bits(h[x]))
    def convert(m):return sum(1<<i for i,k in enumerate(phi) if m>>adj.index(k)&1)
    return any(inc(p,sum(1<<convert(m) for m in bits(q))) for p in side(g,v) for q in side(h,x))

@lru_cache(None)
def direct(a,v,b):
    g,h=G8[a],G8[b]
    out=set()
    c=g[v].bit_count()
    for x in range(8):
        if h[x].bit_count()!=c:continue
        for phi in permutations(bits(h[x])):
            if not compatible(g,v,h,x,phi):continue
            back=dict(zip(phi,bits(g[v])))
            cases=tuple(sorted((back[y],sum(1<<back[z] for z in bits(P))) for y,P in rigid_cases(b,x)))
            out.add(cases)
    return tuple(sorted(out))
@lru_cache(None)
def bi(g,y,mask):
    left=1<<y;seen=left;right=0
    while True:
        n=0
        for i in bits(left): n|=g[i]
        n&=mask
        if n&left:return False
        right |= n
        n=0
        for i in bits(right):n|=g[i]
        n&=mask
        if n&right:return False
        left |= n
        if (left|right)==seen:return True
        seen=left|right

@lru_cache(None)
def feasible(a,H,v,y,P):
    g=G8[a]
    D=1<<v
    while True:
        D1=D
        for i in bits(D):D1|=g[i]&~(H|P)
        if D==D1:break
        D=D1
    return not bi(g,y,255^D)

@lru_cache(None)
def row(a,H,v):
    assert not H>>v&1
    return tuple(b for b in range(7)
                 if any(all(feasible(a,H,v,y,P) for y,P in cs) for cs in direct(a,v,b)))

@lru_cache(None)
def possible(a,H):
    return all(row(a,H,v) for v in bits(255^H))

def minimal(a):
    return [H for H in range(256) if possible(a,H) and all(not possible(a,H^(1<<v)) for v in bits(H))]

if __name__=='__main__':
    for a,g in enumerate(G8):
        ms=minimal(a)
        print(a,len(ms),Counter(H.bit_count() for H in ms))
        for H in ms[:4]:
            print(' '.join(''.join(map(str,row(a,H,v))) or 'x' if not H>>v&1 else '-' for v in range(8)))

