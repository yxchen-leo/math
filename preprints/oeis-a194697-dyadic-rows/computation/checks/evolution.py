"""Two lattice processes from the Left to Solve statement for OEIS A194697.

This implementation retains all edges. At a tick it revisits new leaves and
sources of simultaneously crossing proposals. A dormant old leaf with no
free proposal can never regain one since all blocking sets grow.
"""
from collections import defaultdict

def edge(p, q):
    return (p, q) if p < q else (q, p)

def cross(e):
    (x,y), (a,b) = e
    return ((x,b), (a,y)) if x != a and y != b else None

def turns(u, p):
    x,y = p
    i,j = x-u[0], y-u[1]
    if not i: return ((x-1,y+j), (x+1,y+j))
    if not j: return ((x+i,y-1), (x+i,y+1))
    return ((x+i,y), (x,y+j))

def boundary(m):
    for i in range(m):
        yield ((-i-1,i),(-i,i))
        yield ((-i-1,i),(-i-1,i+1))

def narrow(p):
    x,y = p
    return p != (0,0) and x <= 2*y and y <= 2*x

def corner(m):
    def mask(p):
        return p != (-m,m) and p[0] <= 2*p[1]
    return mask

def layers(start, active, steps, *, audit=False):
    graph = set(start)
    live = {}
    def touch(p, u):
        live[p] = None if p in live else u
    for p,u in graph:
        touch(p,u)
        touch(u,p)
    visit = {p for p,u in live.items() if u is not None and active(p)}
    for tick in range(1,steps+1):
        offers = defaultdict(list)
        for p in visit:
            for q in turns(live[p], p):
                e = edge(p, q)
                if e not in graph and cross(e) not in graph:
                    offers[e].append(p)
        if audit:
            check = {e for p,u in live.items() if u is not None and active(p)
                     for q in turns(u,p) for e in (edge(p,q),)
                     if e not in graph and cross(e) not in graph}
            assert set(offers) == check
        future, chosen = set(), set()
        for e, sources in offers.items():
            if cross(e) in offers:
                future.update(sources)
            else:
                chosen.add(e)
                p,q = e
                touch(p,q)
                touch(q,p)
                future.update(e)
        graph.update(chosen)
        visit = {p for p in future if live[p] is not None and active(p)}
        yield chosen

def wedge_layers(n, **kw):
    start = {((0,0),(1,1))}
    if n > 0:
        yield start
        yield from layers(start, narrow, n-1, **kw)

def corner_layers(m,n,**kw):
    yield from layers(boundary(m), corner(m), n, **kw)

def place(h, b, p):
    x,y = 2*h+p[0], h+p[1]
    return (y,x) if b else (x,y)

def copy(h, b, edges):
    return {edge(place(h,b,p),place(h,b,q)) for p,q in edges}

def prefix(h):
    return 2*((h+2)//3)

def deviation(h):
    """Predicted narrow minus doubled-corner count on first disagreement."""
    i = h.bit_length()-1
    assert h >= 2 and 1 << i == h
    if i % 2: return -(1 << (i//2))
    if i == 2: return -8
    return -12 * (1 << (i//2-2))
