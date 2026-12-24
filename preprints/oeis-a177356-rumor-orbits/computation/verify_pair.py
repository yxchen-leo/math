"""Exact finite checks for the rational and two-column lemmas, Sections 44-46.

No enormous power 2**(2**s+s) is materialized for the infinite family.
The algebra of the two fixed words and the error bounds are checked separately.
"""

from collections import Counter
from fractions import Fraction
from math import gcd


def sigma(w):
    return sum(i << i for i in range(w.bit_length()) if (w >> i) & 1)


def order(q):
    r, h = 2 % q, 1
    while r != 1:
        r = 2 * r % q
        h += 1
    return h


def vp(n, p):
    e = 0
    while n and n % p == 0:
        n //= p
        e += 1
    return e


def largest_prime(q):
    for p in range(3, q + 1, 2):
        if q % p == 0:
            while q % p == 0:
                q //= p
            if q == 1:
                return p
    raise ValueError(q)


def check_rationals(qmax=129):
    checked = 0
    for q in range(3, qmax + 1, 2):
        p = largest_prime(q)
        period = order(q)
        c = vp((1 << order(p)) - 1, p)
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            # F(x) = sum of the doubling orbit with weights 2**(-i).
            r, h = a, 0
            for _ in range(period):
                h = 2 * h + r
                r = 2 * r % q
            w = (1 << period) - 1
            f = Fraction(2 * h, w * q)
            x = Fraction(a, q)
            for u in (-100, -1, 0, 1, 6, 177356):
                eta = (-u * x - f) % 1
                assert (w * eta + period * x).denominator == 1
                assert vp(eta.denominator, p) == vp(q, p) + c
                checked += 1
    return checked


def step(m, d):
    return 2 * d + (m if d <= 0 else -m)


def next_entry(p, u, v, j, b, c, num=657, den=1024):
    e = 2 * p - j * b - c
    x, y = min(num, 2 * u - den * b), min(num, 2 * v - den * c)
    if min(0, j) < e < max(0, j) + 3 and x > 0 and y > 0:
        return e, x, y


def table():
    states = Counter({(p, 657, 657): 1 for p in range(-1, 3)})
    cells, branches = [len(states)], [sum(states.values())]
    for j in range(-1, 20):
        out = Counter()
        for (p, u, v), count in states.items():
            for b in (0, 1):
                for c in (0, 1):
                    key = next_entry(p, u, v, j, b, c)
                    if key is not None:
                        out[key] += count
        states = out
        cells.append(len(states))
        branches.append(sum(states.values()))
    assert cells == [4, 6, 4, 9, 11, 10, 9, 15, 10, 9, 9, 3,
                     4, 3, 5, 9, 13, 8, 13, 15, 4, 0]
    assert not branches[-1] and branches[-2] > 0
    return cells, branches


def check_window():
    totals = 0
    for a in range(5, 15):
        big = 1 << a
        n = big - a - 2
        m = big - 2
        for x in range(1, n + 1):
            totals += 1
            state = x
            d = n + 2 - 2 * x
            bits, y = {}, {n: x}
            found = False
            for j in range(n + 1, big + a + 20):
                bit = int(2 * y[j - 1] > j)
                bits[j] = bit
                y[j] = 2 * y[j - 1] - j * bit
                assert d == j + 1 - 2 * y[j - 1]
                assert 1 <= y[j] <= j
                if d > 0 and 1024 * d <= 367 * (j + 1):
                    found = True
                state = (2 * state) % j
                d = step(j, d)
            assert found
            row = 0
            for j in range(m + 1, m + a + 1):
                row = 2 * row + bits[j]
            p = y[m] - row
            tall = False
            for k in range(-2, 20):
                t = big + k
                assert min(0, k) < p < max(0, k) + 3
                tall |= (1024 * y[t] >= 657 * (t + 1) or
                         1024 * y[t + a] >= 657 * (t + a + 1))
                if k == 19:
                    break
                b, c = bits[t + 1], bits[t + a + 1]
                p = 2 * p - (k + 1) * b - c
                row = 2 * row - big * b + c
                assert p == y[t + 1] - row
            assert tall
    return totals


def check_example():
    length = 25
    h, k = 19_206_409, 10_764_361
    assert f"{h:025b}" == "1001001010001000100001001"
    assert f"{k:025b}" == "0101001000100000001001001"
    assert sigma(h) - 23 * h == k and sigma(k) <= 23 * k
    u = max(Fraction(w % (1 << r), 1 << r)
            for w in (h, k) for r in range(1, length + 1))
    assert u == Fraction(k, 1 << 24)
    assert Fraction(367, 1024) - (1 - u) == Fraction(73, 1 << 24)
    for s in (64, 65, 128, 1024):
        a = (1 << s) + s
        i = a - s - length
        # Compress the long trailing zeroes. Divide C and the endpoint by 2**i.
        c = (1 << s) * h + k
        e = (s + 23) * k - sigma(k)
        assert c == (i + 2) * h + sigma(h)
        assert sigma(c) + (i - a + 2) * c == (1 << s) * k - e
        # Since a+21 < 2**(a-s), (a+21)/2**a < 2**(-s).
        assert a - s > (a + 21).bit_length()
        assert (s + 24) << (24 + length) < 1 << s
        assert 0 < e < (s + 23) * k
    return 1 - u


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print("rational transitions", check_rationals())
    cells, branches = table()
    print("states", *cells)
    print("paths", *branches)
    print("integer windows", check_window())
    print("explicit asymptotic lower constant", check_example())
