"""Exact finite checks for Optimal coordinate decompositions for a mass counterexample.

Requires Python 3.10+. This does not verify the analytic comass inputs or the
continuous-variable argument. Every comparison here uses integers or fractions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

FULL = 65535
IMAG = 0xAAAA
PAIRS = tuple(3 << (2*i) for i in range(8))
M = (2, 32, 36, 96, 64, 64)
CAP = (3, 16, 18, 48, 32, 32)


def parities(mask):
    return tuple((mask & pair).bit_count() % 2 for pair in PAIRS)


def member(mask):
    p = parities(mask)
    return (len(set(p[:4])) == len(set(p[4:])) == 1
            and (mask & IMAG).bit_count() % 2 == 0)


def kind(mask):
    p = parities(mask)
    if not any(p):
        return min((mask & 255).bit_count(), (mask >> 8).bit_count()) // 2
    if not all(p):
        return 3
    return 4 + (mask & 170).bit_count() % 2


def sign(mask):
    p = parities(mask)
    cnt = sum(((mask & IMAG & pair) != 0) * r for r, pair in zip(p, PAIRS))
    assert cnt % 2 == 0
    return (-1)**(cnt//2)


def check_classes(code, blades):
    fours = [s for s in code if s.bit_count() == 4]
    assert len(fours) == 44
    signatures = [(14, 0), (6, 8), (6, 0), (2, 8), (2, 0), (0, 8)]
    assert Counter(map(kind, blades)) == Counter(dict(enumerate(M)))
    assert len(set(signatures)) == 6
    for x in blades:
        h = Counter((s & x).bit_count() for s in fours)
        assert (h[4], h[1]) == signatures[kind(x)]
        assert kind(FULL ^ x) == kind(x)
        inversions = sum(((1 << i)-1 & (FULL ^ x)).bit_count()
                         for i in range(16) if (x >> i) & 1)
        assert sign(x) * sign(FULL ^ x) == (-1)**inversions
    inc = [tuple((x >> i) & 1 for x in blades if kind(x) == 2)
           for i in range(16)]
    for i in range(16):
        for j in range(16):
            assert (inc[i] == inc[j]) == (i//2 == j//2)
    fours_of_pairs = list(combinations(range(8), 4))
    for flips in product((-1, 1), repeat=8):
        if len(set(flips)) == 1:
            continue
        negatives = sum(prod(flips[j] for j in group) < 0
                        for group in fours_of_pairs)
        assert min(negatives, 70-negatives) >= 20
    print("Six classes, incidence, Hodge signs and pair orientations verified.")


def check_restrictions(code):
    # All proper subspaces containing FULL are contained in one of the
    # hyperplanes tested below. Search for the partition without using
    # the constructive cases in the proof.
    linear = [0]
    for x in code:
        if x not in linear:
            linear += [s ^ x for s in linear]
    assert len(linear) == 512 and set(linear) == set(code)
    ones = linear.index(FULL)
    cuts = [sum(1 << i for i in chosen)
            for chosen in combinations(range(16), 8) if 0 in chosen]
    from random import Random
    Random(364707).shuffle(cuts)
    count = 0
    for f in range(1, 512):
        if (ones & f).bit_count() % 2:
            continue
        sub = [x for j, x in enumerate(linear) if (j & f).bit_count() % 2 == 0]
        assert len(sub) == 256
        cut = next(i for i in cuts if len({x & i for x in sub}) == 256
                   and len({x & (FULL ^ i) for x in sub}) == 256)
        assert cut.bit_count() == 8
        count += 1
    assert count == 255
    print("Each of 255 hyperplanes through the all-ones word admits two restrictions.")


def check_matrix():
    # Each row represents a pair of vertices of the first simplex.
    # L at a vertex is either q, 1 or 0. The other factors are products
    # of affine functions, so two-vertex polarization gives each entry.
    vertices = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    pairs = [(p, r) for i, p in enumerate(vertices) for r in vertices[i:]]

    def moment(items):
        if any(b for x, a, b in items):
            return Q(0)
        k = sum(x for x, a, b in items)
        return Q(comb(2*k, k), 4**k)

    def trans(items):
        return prod(1-a for x, a, b in items), prod(b for x, a, b in items)

    def entry(u, v):
        s, t = trans(u)
        m, n = trans(v)
        return 256*moment(u+v) + 128*(s*m+t*n + moment(u)*(m+n) + moment(v)*(s+t))

    H = [[entry(u, v) for v in pairs] for u in pairs]
    assert H == [[294,144,176,224,0,224], [144,96,64,128,0,128],
                 [176,64,128,128,0,128], [224,128,128,256,0,256],
                 [0,0,0,0,0,0], [224,128,128,256,0,256]]
    assert Q(38,179) < Q(2,9)
    for z in (Q(1,50), Q(38,179)):
        assert 2-109*z+179*z*z < 0
    assert Q(32,50) == Q(4,5)**2 and Q(18,5) > 2
    print("All 36 polynomial coefficients and both endpoint signs verified.")

def check_finite():
    lower = [Q(14142,10000), Q(56568,10000), Q(6),
             Q(97976,10000), Q(8), Q(8)]
    upper = [Q(14143,10000), Q(56572,10000), Q(6),
             Q(97980,10000), Q(8), Q(8)]
    assert all(l*l <= m <= h*h for l, h, m in zip(lower, upper, M))
    assert sum(upper) < Q(3888,100)
    assert sum(upper)**2 < 38*40
    table = {'0':3745, '1':3321, '2':3286, '01':3179, '02':3145,
             '12':2721, '012':2579, '4':3086, '04':2945}
    seen = set()
    for mask in range(1,64):
        used = [i for i in range(6) if (mask >> i) & 1]
        demand = 38 - sum(CAP[i] for i in used)
        if demand <= 0:
            continue
        key = ''.join(map(str, used)).replace('5','4')
        seen.add(key)
        s = Q(table[key], 100)
        assert s <= sum(lower[i] for i in range(6) if i not in used)
        assert demand/s**2 + Q(1,6000) < 38/Q(3888,100)**2
        if mask != 1:
            # With signed inputs the first capacity is 2.
            assert (demand+(mask&1))/s**2 < 36/sum(upper[1:])**2
    assert 38/sum(lower)**2 < 36/sum(upper[1:])**2
    assert 1-36/sum(lower[1:])**2 > Q(9743,10000)
    assert seen == set(table)
    digits = 15
    from math import isqrt
    lo = [Q(isqrt(m*10**(2*digits)), 10**digits) for m in M]
    hi = [x+Q(1,10**digits) for x in lo]
    assert Q(97484778346945,10**14) < 1-38/sum(lo)**2
    assert 1-38/sum(hi)**2 < Q(97484778346946,10**14)
    print("All 64 capacity subsets and the decimal enclosure verified.")


if __name__ == "__main__":
    C = [i for i in range(65536) if member(i)]
    blades = [s for s in C if s.bit_count() == 8]
    check_classes(C, blades)
    check_restrictions(C)
    check_matrix()
    check_finite()
