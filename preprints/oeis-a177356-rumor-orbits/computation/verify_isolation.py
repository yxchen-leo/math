"""Exact small checks of the two proofs of separation in the 2-adic congruence.

Every comparison uses integers. The two asymptotic proofs are in the notes.
Run from the project root with python -B in a normal build (no -O).
"""
from array import array
from collections import Counter
from functools import lru_cache
from itertools import product


def sigma(a):
    return sum(i << i for i in range(a.bit_length()) if (a >> i) & 1)


def values(b, v, multiplier=1, mask=0):
    """All values in binary order from low to high bits."""
    n = 1 << b
    xs = [0]
    for i in range(b):
        weight = ((v-i) << i) * (multiplier if (mask >> i) & 1 else 1)
        xs += [(x+weight) % n for x in xs]
    return xs


@lru_cache(None)
def layer(b, v):
    """Return 2^b times E, C, and Q_b(v-b) via integer coincidences."""
    xs = values(b, v)
    cnt = Counter(xs)
    energy = sum(c*c for c in cnt.values())
    cnt_even = Counter(xs[::2])
    odd_diff = 2*sum(cnt_odd*cnt_even[t] for t, cnt_odd in Counter(xs[1::2]).items())
    if b:
        lower = Counter(x % (1 << (b-1)) for x in xs[:1 << (b-1)])
        primitive = energy-2*sum(t*t for t in lower.values())
    else:
        primitive = 0
    return energy, odd_diff, primitive


def check_layers():
    checks = 0
    for b in range(1, 9):
        n = 1 << b
        total = 0
        for v in range(n):
            e, c, q = layer(b, v)
            e0 = layer(b-1, v-1)[0]
            assert e == c + 2*e0
            assert q >= 0
            total += q
            if b >= 2:
                assert c-2*layer(b-1, v)[1] == q-2*layer(b-1, v-1)[2]
            # Q_b(v-b) is a martingale when the argument v-b is extended.
            q1 = layer(b+1, v+1)[2]
            q2 = layer(b+1, v+1+n)[2]
            assert q1+q2 == 4*q
            checks += 1
        assert total*2 == n*n
    return checks


def check_mixed():
    checks = 0
    for b in range(1, 6):
        n = 1 << b
        for multiplier, mask in product(range(1, n, 2), range(n)):
            tot = [0]*n
            for v in range(n):
                xs = values(b, v, multiplier, mask)
                cnt = Counter(xs)
                for w, x in enumerate(xs):
                    tot[w] += cnt[x]
            assert all(2*t == (2+b)*n for t in tot)
            checks += n
    return checks


def preimages(k, u, c):
    return [a for a, f in enumerate(values(k, u)) if a & 1 and f == c % (1 << k)]


def check_lifts():
    checks = 0
    for k in range(2, 11):
        h, r = k//2, (k+1)//2
        m, n = 1 << h, 1 << r
        for u in range(n):
            low = values(r, u)
            for a in range(1, n, 2):
                assert (low[a]+low[-a]+2) % n == 0
            for c, d in ((0, 2), (1, 3), (2, -2), (0, 0), (0, 6), (1, -3)):
                left, right = preimages(r, u, c), preimages(r, u, d)
                if not left or not right:
                    continue
                tables = [values(k, u+n*z) for z in range(m)]
                high = values(h, u-r)
                for a, b in product(left, right):
                    la = b*pow(a, -1, m) % m
                    g = (u*a-sigma(a)-c)//n
                    f = (u*b-sigma(b)-d)//n
                    target = la*g-f
                    direct, even = 0, 0
                    for t in tables:
                        direct += sum(x == c % (m*n) for x in t[a::n])*sum(
                            x == d % (m*n) for x in t[b::n])
                    for t in tables[:m//2]:
                        even += sum((x-c) % (m*n//2) == 0 for x in t[a:m*n//2:n])*sum(
                            (x-d) % (m*n//2) == 0 for x in t[b:m*n//2:n])
                    assert direct == sum((y-la*x-target) % m == 0 for x in high for y in high)
                    assert even == sum((y-la*x-target) % (m//2) == 0
                                       for x in high[:m//2] for y in high[:m//2])
                    checks += 1
    return checks


def check_stopping():
    checks = 0
    for h in range(1, 11):
        n = 1 << h
        for v in range(n):
            vals = values(h, v)
            cnt, max_seen = [], [0]*n
            for j in range(1, h+1):
                m = 1 << j
                row = Counter(z % m for z in vals[:m])
                cnt = [row[y % m] for y in range(n)]
                max_seen = list(map(max, max_seen, cnt))
            for K in range(2, 7):
                if sum(t*t for t in cnt) < 2*K*n:
                    continue
                under = sum(t for t, height in zip(cnt, max_seen) if height < K)
                assert 4*K*under <= (4*K-1)*n
                checks += 1
    return checks


def isolating_statistics(k, width):
    """Slope histogram. Counts are with multiplicity in the odd word."""
    n = 1 << k
    base = array('I', [0])*n
    mask = bytearray(n)
    pairs = [(sigma(a) % n, pow(a, -1, n)) for a in range(1, n, 2)]
    for s, inverse in pairs:
        base[s*inverse % n] += 1
    moments = []
    for d in range(2, width, 2):
        cross = 0
        for s, inverse in pairs:
            u = ((s+d)*inverse) % n
            cross += base[u]
            mask[u] = 1
        moments.append(cross)
    good = sum(value for u, value in enumerate(base) if not mask[u])
    return k, width, good, n//2, sum(value > 0 for value in base), sum(moments), n


def concrete_example(k, width):
    n = 1 << k
    first = None
    for a in range(1, n, 2):
        u = sigma(a)*pow(a, -1, n) % n
        if u < k or u % 2 or u == k:
            continue
        row = set(values(k, u)[1::2])
        if 0 not in row or any(d in row for d in range(1, width)):
            continue
        end = n*(k+1)+u
        start = end-k
        x = (end*a-sigma(a))//n
        assert 1 <= x <= start
        y = x
        for m in range(start+1, end+1):
            y = 2*y % m
            assert (y == 0) == (m == end)
        first = (k, width, a, u, start, x, end)
        break
    return first


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('mixed fixed words', check_mixed())
    print('layers', check_layers())
    print('prefix lifts', check_lifts())
    print('stopped second moments', check_stopping())
    print('k width good_words all_odd support sum_cross_numer denominator')
    for k in (8, 10, 12, 14, 16, 18):
        print(*isolating_statistics(k, 16))
    for k, width in ((8, 8), (12, 16), (14, 32)):
        print('example', concrete_example(k, width))
