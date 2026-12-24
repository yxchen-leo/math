"""Necessary local tests for a minimal K4-free (3,3)-edge-Ramsey graph F.
Every proper subgraph admits an edge two-coloring without a monochromatic
triangle. For any fixed v, the attainable colorings of F[N(v)] from F-v
form a nonempty family of bad edge-colorings. Recoloring all edges at a
neighbor x in F-v keeps the coloring reachable and leaves all other rim
edges fixed. This file computes a finite relaxation of that family.
"""
from stars import *
from critical import star_assignments
from itertools import product
G8 = classes(8)
def edges(g):
    return [(i,j) for i in range(len(g)) for j in bits(g[i]) if i<j]

@lru_cache(None)
def bad_colors(g):
    es=edges(g)
    full,*masks=star_assignments(len(g))
    forbid=[(full^(masks[i]|masks[j]), masks[i]&masks[j]) for i,j in es]
    out=[]
    def go(i,valid,color):
        if i==len(es):
            if not valid: out.append(color)
            return
        a,b=forbid[i]
        go(i+1,valid&~a,color)
        go(i+1,valid&~b,color|(1<<i))
    go(0,full,0)
    return tuple(sorted(out))

@lru_cache(None)
def rows(g,x):
    es=edges(g)
    return tuple(es.index(tuple(sorted((x,y)))) for y in bits(g[x]))

@lru_cache(None)
def constraints(g,x):
    """All 8-neighbor possibilities. A record (b,i,phi,lists)
    means x has link b in G8, with v at i; phi orders the positions
    in b of neighbors of x in g as g-neighbors in increasing order."""
    c=g[x].bit_count()
    forx=[]
    for b,h in enumerate(G8):
        for i in range(8):
            if h[i].bit_count()!=c:continue
            adj = list(bits(h[i]))
            for phi in permutations(adj):
                def convert(m):
                    return sum(1<<r for r,p in enumerate(phi) if m>>adj.index(p)&1)
                masks=tuple(sum(1<<convert(m) for m in bits(S)) for S in side(h,i))
                forx.append((b,i,phi,masks))
    return forx

@lru_cache(None)
def projected(g,x):
    positions=rows(g,x)
    m=sum(1<<y for y in positions)
    return tuple((c&~m, sum(1<<i for i,r in enumerate(positions) if c>>r&1))
                 for c in bad_colors(g))

def close(g,allowed):
    """Each allowed[x] is None (arbitrary neighbor) or a list of
    possible packets of patterns on this rim star. Every nonempty
    fiber must contain at least one entire packet."""
    active=set(range(len(bad_colors(g))))
    filters=[]
    for x,lst in enumerate(allowed):
        if lst is not None:
            m=sorted(set(s for packet in lst for s in packet))
            if not m: return frozenset()
            filters.append((x,m))
    while active:
        old=len(active)
        for x,ps in filters:
            A=projected(g,x)
            groups={}
            for i in active:
                r,s=A[i]
                groups[r]=groups.get(r,0)|(1<<s)
            viable={r for r,w in groups.items() if any(w&p==p for p in ps)}
            active={i for i in active if A[i][0] in viable}
            if not active:return frozenset()
        if len(active)==old: break
    return frozenset(bad_colors(g)[i] for i in active)

def rigid(g):
    C=bad_colors(g)
    return tuple((i,j, ((C[0]>>i)^(C[0]>>j))&1)
                 for i,j in combinations(range(len(edges(g))),2)
                 if all(not ((m^C[0])>>i^(m^C[0])>>j)&1 for m in C))
def side_info(g,x):
    return [r for r in constraints(g,x) if close(g,[None if j!=x else [r[-1]] for j in range(len(g))])]

if __name__=='__main__':
    for a,g in enumerate(G8):
        print('center',a,'B',len(bad_colors(g)))
        opt=[]
        for x in range(8):
            ix=side_info(g,x)
            opt.append([t[-1] for t in ix])
            print('x',x, ''.join(map(str,sorted(set(t[0] for t in ix)))),len(ix))
        print('if all neighbors low',len(close(g,opt)))

