"""Independent checks for the small minimum certificate in A351871Minimum.lean.
Use python -B minimum.py. Pass --direct to use every actual large gcd as well.
"""
from math import gcd
import sys


def out(x, y):
    d = gcd(x, y)
    return d + (x + y) // d


def cases(m):
    for g in range(1, m, 2):
        for r in range(1, m - g, 2):
            a, b = g * r, g * (m - g - r)
            if min(a, b) < m or out(a, b) != m:
                continue
            for h in range(1, b):
                v = h * (b - h) - a
                if v >= m and out(v, a) == b and 4 * (m + v) <= a * a:
                    yield a, b
                    break


def fib_pair(n):
    if not n:
        return 0, 1
    a, b = fib_pair(n // 2)
    c, d = a * (2 * b - a), a * a + b * b
    return (d, c + d) if n % 2 else (c, d)


def check(direct):
    for m in range(1, 16, 2):
        c = sorted(set(cases(m)))
        print(m, c)
        assert len(c) == (6 if m == 15 else 0)
        for a, b in c:
            assert out(a, b) == m and (b == 15 or out(b, m) == 15)

    x = y = 15
    early = []
    for i in range(748):
        early.append(gcd(x, y))
        x, y = y, out(x, y)
    assert max(early) == 1029
    print("early maximum", max(early), "first at", early.index(max(early)))
    print("at 748", x, y)

    X, Y = x + 1, y + 1
    D = Y * Y - X * Y - X * X
    C = abs(D * D - 1)
    print("D", D, "bits(C)", C.bit_length())
    a, b = x, y
    for i in range(95190):
        assert gcd(a, b, C) == 1
        a, b = b, (a + b + 1) % C
        if direct:
            assert gcd(x, y) == 1
            x, y = y, x + y + 1
    assert gcd(a, b, C) == 54503
    f, g = fib_pair(95189)
    L, R = f * X + g * Y - 1, g * X + (f + g) * Y - 1
    assert L % C == a and R % C == b
    assert gcd(L, R) == 54503 and L.bit_length() == 66286
    if direct:
        assert (L, R) == (x, y)
    print("at", 748 + 95190, "gcd", gcd(L, R), "bits", L.bit_length(), R.bit_length())


if __name__ == "__main__":
    check("--direct" in sys.argv)
