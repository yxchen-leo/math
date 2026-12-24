"""Exact finite checks for the Gaussian-cut examples. Standard library only."""
from fractions import Fraction
from itertools import product, combinations
from collections import Counter


def rank(rows):
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = [a / x for a in row]
                break
            row = [a - x*b for a, b in zip(row, basis[i])]
    return len(basis)


def flatten(code, S):
    def split(w, side):
        return tuple(x for j, x in enumerate(w) if (j in S) == side)
    pairs = {(split(w, True), split(w, False)) for w in code}
    L, R = ({p[i] for p in pairs} for i in (0, 1))
    r = rank([int((l, r) in pairs) for r in R] for l in L)
    assert r*len(code) == len(L)*len(R)
    return r


def check(q, k, code):
    pairs = [(i, i+k) for i in range(k)]
    wires = [w+w for w in product(range(q), repeat=k)]
    counts = Counter()
    for n in range(2*k+1):
        for S in combinations(range(2*k), n):
            a = sum(i in S and j in S for i,j in pairs)
            b = sum(i not in S and j not in S for i,j in pairs)
            c = k-a-b
            m, w = flatten(code, S), flatten(wires, S)
            assert m == q**min(n, 2*k-n) == w*q**(2*min(a,b))
            assert w == q**c
            counts[m,w] += 1
    print(q,k, sum(counts.values()), dict(counts))


if __name__ == '__main__':
    check(3, 2, [(x,y,(x+y)%3,(x-y)%3) for x,y in product(range(3),repeat=2)])
    # Extended Reed-Solomon over F5, evaluating at 0,1,2,3,4,infinity.
    check(5, 3, [tuple((a+b*t+c*t*t)%5 for t in range(5))+(c,)
                 for a,b,c in product(range(5),repeat=3)])
