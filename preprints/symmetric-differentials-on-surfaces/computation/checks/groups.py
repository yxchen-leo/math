"""Independent finite checks for the diagonal actions.

No numerical approximation and no external libraries. This checks the characters,
the possible support of stabilizers, and the incidence arithmetic. It has no
model of the ambient varieties or of cohomology.
"""
from itertools import product, combinations_with_replacement

def dot(v, w):
    return sum(a*b for a, b in zip(v, w, strict=True))

def kernel(columns, modulus):
    rows = list(zip(*columns))
    return [a for a in product(range(modulus), repeat=len(columns))
            if all(dot(a, r) % modulus == 0 for r in rows)]

def support(a):
    return sum(x != 0 for x in a)

def prime_blocks(p, d):
    weights = (1, 2) if p == 5 else (1,)
    assert d % len(weights) == 0
    r = d//len(weights)
    elements = []
    codims = []
    for g in product(range(p), repeat=r):
        a = tuple((w*t) % p for t in g for w in weights)
        elements.append(a)
        if not any(g):
            continue
        # A zero immediately before a nonzero gives a translation with no fixed point.
        if any(g[j-1] == 0 and g[j] != 0 for j in range(r)):
            continue
        assert all(g)
        codims.append(support(a))
    return elements, min(codims)

def actions(n):
    d = n+3
    if n in (2, 3, 5):
        return prime_blocks(n, d)
    if n == 4:
        cols = [(1,0,0),(0,1,0),(0,0,1),(-1,-1,0),
                (-1,0,-1),(0,-1,-1),(-1,-1,-1)]
        elements = kernel(cols, 4)
    elif n == 6:
        b = kernel([(1,*t) for t in product(range(2), repeat=3)] + [(0,1,0,0)], 2)
        c = kernel([(1,*t) for t in product(range(3), repeat=2)], 3)
        elements = [tuple((3*x+4*y) % 6 for x, y in zip(u, v, strict=True))
                    for u in b for v in c]
    else:
        raise ValueError(n)
    assert len(elements) == len(set(elements))
    return elements, min(support(a) for a in elements if any(a))

def audit(n):
    d = n+3
    g, codim = actions(n)
    assert codim >= 3
    tuples = list(combinations_with_replacement(range(d), n))
    remaining = [tuple(x.count(j) for j in range(d)) for x in tuples]
    for a in g:
        remaining = [m for m in remaining if dot(a, m) % n == 0]
    assert remaining == [tuple(n if i == j else 0 for j in range(d)) for i in range(d)]
    bad = d + (d+n-4) - 3*(d-2)
    collisions = [k*d+d-1-2*k*(d-2) for k in (2, 5)]
    assert bad == -1 and collisions[0] < 3 and collisions[1] < 0
    assert len(remaining) == d < (n+1)*(n+2)//2
    print(n, d, len(g), codim, len(tuples), len(remaining), bad, *collisions)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    print("n d group fix_codim monomials invariant bad pairs quintuples")
    for n in range(2, 7):
        audit(n)
