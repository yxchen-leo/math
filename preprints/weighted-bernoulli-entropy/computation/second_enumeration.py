"""Independent small-dimension completeness check.

This uses exact linear elimination on the actual weight coordinates, plus
strict Fourier--Motzkin feasibility. It does not use orthant rays, a
generic integer evaluation, or the greedy restriction algorithm for its
enumeration. The outputs are compared by equality of full partitions.
"""
import argparse
from itertools import product
from math import gcd
from time import monotonic


def scale(r):
    g=gcd(*r)
    if g<2:
        return r
    return tuple(x//g for x in r)


def orient(r):
    r=scale(r)
    for v in r:
        if v:
            return r if v>0 else tuple(-a for a in r)
    return None


def eliminate(f,h,j):
    return tuple(h[j]*u-f[j]*v for k,(u,v) in enumerate(zip(f,h)) if k!=j)


def possible(strict):
    """Can all these homogeneous linear forms be made strictly positive?"""
    while strict:
        if any(not any(f) for f in strict):
            return False
        if len(next(iter(strict)))==1:
            return all(f[0]>0 for f in strict) or all(f[0]<0 for f in strict)
        pos=[f for f in strict if f[-1]>0]
        neg=[f for f in strict if f[-1]<0]
        keep={f[:-1] for f in strict if f[-1]==0}
        for p in pos:
            for q in neg:
                keep.add(scale(tuple(p[-1]*a-q[-1]*b for a,b in zip(q[:-1],p[:-1]))))
        strict=keep
    return True


def permissible(matrix):
    rows={matrix[0]}
    for i in range(1,len(matrix)):
        rows.add(scale(tuple(a-b for a,b in zip(matrix[i],matrix[i-1]))))
    return possible(rows)


def pattern(matrix,c):
    sums=[(0,)*len(matrix[0])]
    for times,u in zip(c,matrix):
        for _ in range(times):
            sums += [tuple(a+b for a,b in zip(u,v)) for v in sums]
    seen={}
    return bytes(seen.setdefault(t,len(seen)) for t in sums)


def all_partitions(c):
    d=len(c)
    mat = tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
    initial=set()
    for f in product(*(range(-x,x+1) for x in c)):
        r=orient(f)
        if not r:
            continue
        # On strictly increasing weights every suffix of one sign
        # gives a form which is strictly of that sign. It cannot vanish.
        t=[sum(r[j:]) for j in range(d)]
        if min(t)<0<max(t):
            initial.add(r)
    visited=set()
    result=set()

    def visit(matrix,forms):
        result.add(pattern(matrix,c))
        if len(matrix[0])==1:
            return
        for h in forms:
            j=next(i for i,a in enumerate(h) if a)
            raw=tuple(eliminate(f,h,j) for f in matrix)
            g=gcd(*(a for row in raw for a in row))
            assert g>0
            child=raw if g==1 else tuple(tuple(v//g for v in row) for row in raw)
            if child in visited or not permissible(child):
                continue
            visited.add(child)
            if len(child[0])==1:
                result.add(pattern(child,c))
            else:
                more={orient(eliminate(f,h,j)) for f in forms if f!=h}
                assert None not in more
                visit(child,more)
    visit(mat,initial)
    return result


def blocks(m):
    # Independent enumeration of ordered multiplicities by cut masks.
    for mask in range(1<<(m-1)):
        t=[1]
        for j in range(m-1):
            if mask>>j&1:
                t.append(1)
            else:
                t[-1]+=1
        yield tuple(t)


def cross(m):
    from arrangement import flats, signature, integral_weights
    start=monotonic()
    count=0
    for c in blocks(m):
        alt=all_partitions(c)
        direct=set()
        for r,_ in flats(c,check=True):
            key=bytes(signature(integral_weights(c,r)))
            if key in direct:
                raise AssertionError(('duplicate',c,key))
            direct.add(key)
        if direct!=alt:
            raise AssertionError((c,len(direct),len(alt),next(iter(direct^alt))))
        count+=len(direct)
    print('all partitions agree',m,count,'elapsed',round(monotonic()-start,2),flush=True)
    return count


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('m',type=int)
    args=cli.parse_args()
    assert 1<=args.m<=8
    cross(args.m)
