"""Exact finite checks for the third-moment argument.

The root-of-unity computations use Z[X]/(X^(n/2)+1), n a power of two.
No floating point or numerical tolerance is used.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

from verify_isolation import values, sigma, layer


def valuation(a):
    assert a
    return (a & -a).bit_length()-1


@lru_cache(None)
def triple(k, v):
    xs = values(k, v)
    n = 1 << k
    groups = defaultdict(list)
    for a, x in enumerate(xs):
        groups[x].append(a)
    total = sum(len(g)**3 for g in groups.values())
    ts = [0]*k
    for group in groups.values():
        num = Counter(a & 1 for a in group)
        for a, c in product(group, repeat=2):
            if c != a and not (a-c) % 2:
                ts[valuation(c-a)] += num[1-a % 2]
    if k:
        prev = triple(k-1, (v-1) % (n//2))[0]
        assert total == 2*prev + 3*layer(k, v)[1] + 3*sum(ts)
    return total, tuple(ts)


def word_poly(table, n, s):
    out = [0]*n
    for x in table:
        out[s*x % n] += 1
    return out


def convolution(x, y):
    n = len(x)
    out = [0]*n
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[(i+j) % n] += a*b
    return out


def reduce_root(p):
    m = len(p)//2
    return [a-b for a, b in zip(p[:m], p[m:])]


def polynomial_lift(r, h, u, shift, R, A, B, C, split):
    """Check all, even, and each low-t truncation of the two frequency sums."""
    m, n = 1 << r, 1 << h
    assert R % 2 and (B-A) % 2 and not (C-A) % 2
    assert split == (C == A)
    assert u*R % m == sigma(R) % m
    v, V, U = u-shift, u-shift-r, u-r
    f0 = lambda x: v*x-sigma(x)
    assert (f0(A)-f0(B)) % m == (f0(A)-f0(C)) % m == 0
    gC, gB = (f0(C)-f0(A))//m, (f0(B)-f0(A))//m
    a1 = (C-A)*pow(R, -1, n) % n
    a2 = (B-A)*pow(R, -1, n) % n
    gR = (u*R-sigma(R))//m
    high, native = values(h, V), values(h, U)
    rows = []
    for q in range(n):
        z = -(gR+native[q])*pow(R, -1, n) % n
        assert ((u+m*z)*(R+m*q)-sigma(R+m*q)) % (m*n) == 0
        actual = lambda a: (v+m*z)*a-sigma(a)
        ta, tb, tc = [[actual(D+m*x) for x in range(n)] for D in (A, B, C)]
        for x, y, p in product(range(n), repeat=3):
            if split and not (x-p) % 2:
                continue
            sc = (tc[p]-ta[x])//m % n
            sb = (tb[y]-ta[x])//m % n
            assert sc == (gC+(C-A)*z+high[p]-high[x]) % n
            assert sb == (gB+(B-A)*z+high[y]-high[x]) % n
            rows.append((sc, sb))
    whole, even = [0]*n, [0]*n
    lows = [[0]*n for _ in range(h+1)]
    for s, t in product(range(n), repeat=2):
        # The expression has no normalizations in this check.
        p = word_poly(native, n, -a1*s-a2*t)
        p = convolution(p, word_poly(high, n, t))
        if split:
            pair = [0]*n
            for d in (0, 1):
                z = convolution(word_poly(high[d::2], n, -s-t),
                                word_poly(high[1-d::2], n, s))
                pair = [i+j for i, j in zip(pair, z)]
        else:
            pair = convolution(word_poly(high, n, -s-t), word_poly(high, n, s))
        p = convolution(p, pair)
        phase = s*gC+t*gB-(s*a1+t*a2)*gR
        p = [p[(i-phase) % n] for i in range(n)]
        real = [0]*n
        for x, y in rows:
            real[(x*s+y*t) % n] += 1
        assert p == real
        for i, value in enumerate(p):
            whole[i] += value
            if not (s % 2 or t % 2):
                even[i] += value
            for l in range(h+1):
                if not t % (n >> l):
                    lows[l][i] += value
    def check(out, a, b):
        nsol = sum(not (x % a or y % b) for x, y in rows)
        assert reduce_root(out) == [nsol*a*b] + [0]*(n//2-1)
    check(whole, n, n)
    check(even, n//2, n//2)
    for l in range(h+1):
        check(lows[l], n, 1 << l)
    return n*n


def test_lifts():
    cases = Counter()
    for r, h in [(2, 1), (2, 2), (3, 2), (3, 3), (4, 3)]:
        m = 1 << r
        for shift, R in product((0, 2, -2, 4), range(1, m, 2)):
            u = sigma(R)*pow(R, -1, m) % m
            xs = values(r, u-shift)
            for a, b, c in product(range(m), repeat=3):
                if (a-b) % 2 and not (a-c) % 2 and xs[a] == xs[b] == xs[c]:
                    key = ('split' if a == c else 'far', r, h)
                    if cases[key] >= 3*(1 << (2*h)):
                        continue
                    cases[key] += polynomial_lift(r, h, u, shift, R, a, b, c, a == c)
    return cases


def times(a, m):
    """Count admissible odd lifts at the small ordinary slope m."""
    k = m-a
    if k <= 0:
        return []
    out = []
    for x in range(1, a+1):
        y, word = x, 0
        for i in range(a+1, m):
            b = int(2*y > i)
            y, word = 2*y-i*b, 2*word+b
        d, w = m+1-2*y, 2*word+1
        assert ((m*w-sigma(w))-(d-1)) == x << k
        out.append((d, w))
    return out


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for k in range(1, 10):
        totals = sum(triple(k, v)[0] for v in range(1 << k))
        print('k, sum of third moments times 2^k, 2^(2k)', k, totals, 1 << (2*k))
    freqs = test_lifts()
    print('lift frequencies', sum(freqs.values()), sorted(freqs.items()))
    print('signed endpoint checks', sum(len(times(n, n+k)) for n in range(1, 72)
                                        for k in range(1, 25)))
