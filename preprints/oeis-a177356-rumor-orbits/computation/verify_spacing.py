"""Exact small checks for the split, inverse suffix weight and first competing value.
Run python -B verify_spacing.py from this directory. No floating point tests.
"""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from functools import lru_cache

from verify_isolation import sigma, values, layer
from verify_triple import triple


@lru_cache(None)
def opposite(k, v):
    f = values(k, v)
    cnt = Counter((a & 1, y) for a, y in enumerate(f))
    out = [cnt[1-a%2, y] for a, y in enumerate(f)]
    assert sum(out) == layer(k, v)[1]
    return out


def test_splits():
    tcnt = masks = 0
    for k in range(2, 9):
        for v in range(1 << k):
            ts = triple(k, v)[1]
            for d in range(1, k):
                z1, z2 = opposite(k, v), opposite(k-d, v-d)
                assert ts[d] == sum(z1[a]*z2[a >> d] for a in range(1 << k))
                tcnt += 1
                for r in range(d, k+1):
                    short = opposite(r, v)
                    sm = (1 << r)-1
                    raw = sum(short[a & sm]*z2[a >> d] for a in range(1 << k))
                    weighed = sum(sum(short[(q << d):((q+1) << d)]) *
                                   sum(z2[q::(1 << (r-d))])
                                   for q in range(1 << (r-d)))
                    assert raw == weighed
                    if r == d:
                        assert raw == sum(short)*sum(z2)
                    if r == k:
                        assert raw == ts[d]
                    masks += 1
    return tcnt, masks


def test_diagonal():
    cases, past = 0, 0
    for d in range(1, 5):
        for n in range(1, d+min(d, 3)+1):
            k = d+n
            low, high = 1 << d, 1 << n
            for a in range(1, low, 2):
                for c in (0, 1, 2, 3, 4, 7, 8, -1):
                    u = (sigma(a)+c)*pow(a, -1, low) % low
                    g = (u*a-sigma(a)-c)//low
                    f = values(n, u-d)
                    actual = 0
                    j = max(0, n-d)
                    z0 = [None]*(1 << j)
                    for x in range(high):
                        aa = a+low*x
                        z = (-(g+f[x])*pow(aa, -1, high)) % high
                        v = u+low*z
                        assert (v*aa-sigma(aa)-c) % (1 << k) == 0
                        zs = z % (1 << j)
                        xx = x % (1 << j)
                        assert z0[xx] is None or z0[xx] == zs
                        z0[xx] = zs
                        actual += sum((v*(a+low*y)-sigma(a+low*y)-c) % (1 << k) == 0
                                      for y in range(1-x%2, high, 2))
                    predicted = sum(sum(opposite(n, (u-d+low*z) % high)[x::1 << j])
                                    for x, z in enumerate(z0))
                    assert predicted == actual
                    cases += 1
                    past += int(j > 0)
    return cases, past


def test_weight():
    tests = 0
    for h in range(2, 7):
        n = 1 << h
        for j in range(1, h+1):
            for v in range(min(n, 14)):
                f = values(h, v)
                top = values(j, v-h+j)
                cnt = Counter(top)
                omega = [Fr(1, cnt[y]) for y in top]
                assert sum(omega) == len(cnt)
                target = Counter()
                for b, fb in enumerate(f):
                    target[fb] += omega[b >> (h-j)]
                distinct = {(b % (1 << (h-j)), fb) for b, fb in enumerate(f)}
                assert target == Counter(y for q, y in distinct)
                for lam in range(1, min(n, 9), 2):
                    for t in range(n):
                        raw, weighted, support = 0, 0, 0
                        for x, mul in Counter(f).items():
                            y = (lam*x+t) % n
                            raw += mul*f.count(y)
                            weighted += mul*target[y]
                            support += mul*(y in target)
                        assert support <= weighted <= raw
                        tests += 1
                for l in range(h-j+1):
                    m = 1 << l
                    sums = Counter()
                    for y, z in target.items():
                        sums[y % m] += z
                    assert all((1 << j)*sums[y] == len(cnt)*z
                               for y, z in Counter(x % m for x in f).items())
    return tests


def spacing(k, cap_mult=4):
    n, bound = 1 << k, k*cap_mult
    # f_u(2b+1)=u(2b+1)-2(sig(b)+b).
    # The d-th column of the table is an arithmetic progression in d.
    arr = [(pow(a, -1, n), sigma(a)) for a in range(1, n, 2)]
    count = Counter(inv*s % n for inv, s in arr)
    left = set(count)
    separated = []
    total = n//2
    assert sum(count.values()) == total
    moment = Fr(sum(v*v for v in count.values()), total)
    if k <= 11:
        expected = [min(((u*a-sigma(a)-1) % n)+1 for a in range(1, n, 2))
                    for u in sorted(count)]
    for d in range(1, bound+1):
        if d % 2 == 0:
            left.difference_update((inv*(s+d)) % n for inv, s in arr)
        if d in (k//2, k, 2*k, 4*k):
            kept = sum(count[u] for u in left)
            separated.append((d, kept, len(left)))
            if k <= 11:
                assert sum(count[u] for u, first in zip(sorted(count), expected)
                           if first > d) == kept
    return k, total, len(count), str(moment), separated


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable the asserts.')
    print('triple masks', test_splits())
    print('same-target lifts (total, above twice the split)', test_diagonal())
    print('weighted suffix tests', test_weight())
    print('k, mass, occupied, weighted multiplicity, (W, first>W mass, classes)')
    for k in (8, 9, 10, 11, 12, 14, 16, 18):
        print(*spacing(k))
