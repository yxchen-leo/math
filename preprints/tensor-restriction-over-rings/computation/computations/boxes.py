"""Exact checks for the box family. Pure Python 3.10+.

Without --write this checks the accompanying output files in place.
"""
from collections import Counter
from itertools import product
from math import comb, prod
from decimal import Decimal, localcontext
from pathlib import Path
import argparse


def tuples(s):
    return product(*(range(a+1) for a in s))


def delta(a, b):
    return tuple(x-y for x, y in zip(a, b))


def middle(s):
    return [u for u in tuples(s) if sum(u) == sum(s)//2]


def width(s):
    # Inclusion and exclusion for the central coefficient in the box.
    d, t = len(s), sum(s)//2
    a = 0
    for mask in product(range(2), repeat=d):
        z = t - sum((b+1)*m for b, m in zip(s, mask))
        if z >= 0:
            a += (-1)**sum(mask)*comb(z+d-1, d-1)
    return a


def multiplicity(a, n, q):
    return prod(comb(2*n, t)*q**t for t in a)


def block_checks(d, q, n):
    center = (n,)*d
    demand = Counter()
    total = low = 0
    explicit = []
    for s in tuples(center):
        a = delta(center, s)
        multiplicity_a = multiplicity(a, n, q)
        c = middle(s)
        assert len(c) == width(s)
        if d == 2:
            assert len(c) == min(s)+1
        total += multiplicity_a*len(c)
        low += multiplicity_a
        for i, u in enumerate(c):
            for j, v in enumerate(c):
                # The left and right monomials are x^u and x^(s-v).
                z = tuple(A+U+S-V for A,U,S,V in zip(a,u,s,v))
                diff = delta(z, center)
                assert diff == delta(u, v)
                if i == j:
                    assert z == center
                else:
                    assert max(diff)>0 and min(diff)<0 and max(z)<=2*n
                    demand[diff] += multiplicity_a
                    if d == 2 and n <= 3 and q <= 3:
                        explicit.append((diff, s, i, j, multiplicity_a))

    # Make disjoint pools and explicitly book every required slot. Index
    # intervals within a pool describe physical copies without expanding them.
    seen = set()
    use = 0
    for diff, need in sorted(demand.items()):
        if d == 2 and q == 2:
            h = max(diff)
            candidates = [(n+h, n-b) if diff[0] > 0 else (n-b, n+h)
                          for b in range(h, n+1)]
            assert need == sum(multiplicity((n-a,n-b), n, q)*(min(a,b)-h+1)
                               for a in range(h,n+1) for b in range(h,n+1))
        else:
            candidates = [tuple(n+x for x in diff)]
        assert not seen.intersection(candidates)
        seen.update(candidates)
        remaining = need
        for a in candidates:
            extra = delta(tuple(n+x for x in diff), a)
            assert min(extra) >= 0 and max(a) > n
            used = min(remaining, multiplicity(a,n,q))
            remaining -= used
            use += used
        assert remaining == 0, (d,q,n,diff,remaining)
    assert use == sum(demand.values())
    if explicit:
        assert sum(v[-1] for v in explicit) == use
    naive = sum(comb(2*n,j)*q**j for j in range(n+1))**d
    assert naive == low and low <= total
    assert low + use <= (q+1)**(2*d*n)
    return total, low, use, len(demand)


def two_variables(n,q):
    # min(a,b)+1 = sum over all common lower bounds r, from 0 to n.
    current = h = 0
    for i in range(n+1):
        current += comb(2*n,i)*q**i
        h += current**2
    return h, current**2


def ceildiv(a,b):
    return (a+b-1)//b


def direct_case(q,n):
    # Build every nonzero entry in the block factorization over integer
    # monomials. Each actual source slot has a distinct (exponent,serial).
    a = (n,n)
    mat = Counter()
    next_row = 0
    used = Counter()
    available = Counter({(i,j):multiplicity((i,j),n,q)
                         for i,j in tuples((2*n,2*n))})
    for s in tuples(a):
        u0 = delta(a,s)
        c = middle(s)
        for slot in range(available[u0]):
            assert slot == used[u0]
            used[u0] += 1
            for i,u in enumerate(c):
                for j,v in enumerate(c):
                    z = tuple(x+y+w-t for x,y,w,t in zip(u0,u,s,v))
                    key = (next_row+i,next_row+j,z)
                    mat[key]+=1
                    if i != j:
                        candidate = z
                        if q == 2:
                            # Search for the booked unused entry in this pool.
                            if z[0]>n:
                                pool = [(z[0],b) for b in range(z[1],-1,-1)]
                            else:
                                pool = [(b,z[1]) for b in range(z[0],-1,-1)]
                            candidate = next(y for y in pool if used[y]<available[y])
                        assert max(candidate)>n
                        assert used[candidate] < available[candidate]
                        used[candidate] += 1
                        extra = delta(z, candidate)
                        assert min(extra) >= 0
                        after = tuple(x+y for x,y in zip(candidate,extra))
                        mat[next_row+i,next_row+j,after] -= 1
            next_row += len(c)
    assert {k:v for k,v in mat.items() if v} == {(j,j,a):1 for j in range(next_row)}
    assert next_row == two_variables(n,q)[0]
    print(f"explicit d=2 q={q} n={n}: output={next_row} consumed={sum(used.values())} distinct source slots")

def big_counts(n,q):
    # Equivalent prefix recurrence, with one binomial update per step.
    h, z, term = 1, 1, 1
    for i in range(1,n+1):
        term, rem = divmod(term*q*(2*n-i+1),i)
        assert rem == 0
        z += term
        h += z*z
    assert term == comb(2*n,n)*q**n
    return h,z*z


def report():
    rows = ["d\tq\tn\twidth_capacity\tmatching_capacity\toff_diagonal_slots\tdifference_types\tcopies\tmatching_copies"]
    for d, q, limit in [(1,2,12),(2,2,12),(2,3,12),(3,4,6),(4,5,4),(5,6,3)]:
        for n in range(1,limit+1):
            h, z, c, t = block_checks(d,q,n)
            if d == 2:
                assert (h,z) == two_variables(n,q) == big_counts(n,q)
            target = (4*q)**(n*d)
            rows.append("\t".join(map(str,[d,q,n,h,z,c,t,ceildiv(target,h),ceildiv(target,z)])))
    print(f"slot demands checked for {len(rows)-1} triples")
    stats = ["q\tn\tcopies\tmatching_copies\tunrounded_ratio_over_n\tunrounded_cost_divided_by_unrounded_matching_cost"]
    with localcontext() as ctx:
        ctx.prec = 28
        for q in [2,3]:
            for n in [1,2,3,4,5,10,20,40,100,500,1000,5000]:
                h,z = big_counts(n,q)
                t = (4*q)**(2*n)
                r,r0 = ceildiv(t,h), ceildiv(t,z)
                assert (r-1)*h < t <= r*h and (r0-1)*z < t <= r0*z
                stats.append(f"{q}\t{n}\t{r}\t{r0}\t{Decimal(t)/(h*n):.12f}\t{Decimal(z)/h:.12f}")
                if n == 5000:
                    print(stats[-1])
    return {"box_slots.tsv":rows, "surface.tsv":stats}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: checks use assert.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate the two reference tables")
    args = parser.parse_args()
    for q,n in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
        direct_case(q,n)
    for filename,rows in report().items():
        s = "\n".join(rows)+"\n"
        path = Path(__file__).with_name(filename)
        if args.write:
            path.write_bytes(s.encode("ascii"))
        assert path.read_text(encoding="ascii")==s
