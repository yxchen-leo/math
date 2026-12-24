"""Two integer determinants for p = 2*q - 1. No floating-point decisions."""
from __future__ import annotations

import argparse
from fractions import Fraction
from math import gcd, isqrt


def det(matrix):
    """Bareiss elimination with checked exact divisions and row pivoting."""
    a = [row[:] for row in matrix]
    d = len(a)
    sign = prev = 1
    for i in range(d - 1):
        if not a[i][i]:
            j = next((j for j in range(i + 1, d) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        piv = a[i][i]
        for j in range(i + 1, d):
            for k in range(i + 1, d):
                t, rem = divmod(piv * a[j][k] - a[i][k] * a[j][i], prev)
                assert rem == 0
                a[j][k] = t
        prev = piv
    return sign * a[-1][-1]


def ramp(m, u):
    return min(3*u, m, 3*(m-u))


def determinants(q):
    """q is assumed prime, q = 1 (mod 6)."""
    assert q >= 7 and q % 6 == 1
    d = (q-1)//2
    g = range(1, d+1)
    e, o = [], []
    for u in range(q):
        e.append(2*q + (-1)**u * (ramp(2*q, u) - ramp(2*q, u+q)))
        o.append(sum((0, 1, 0, -1)[(q*u+j) % 4]*ramp(4*q, u+j*q) for j in range(4)))
    assert e[0] == o[0] == 0
    assert all(e[u] == e[-u] and o[u] == -o[-u] for u in g)
    inv = [pow(t, -1, q) for t in g]
    return tuple(det([[z[t*s % q] for s in inv] for t in g]) for z in (e, o))


def ratio(q):
    e, o = determinants(q)
    return Fraction((1 << (q-1)) * e*e, q*o*o)


def decision(q, value):
    p = 2*q-1
    return value.numerator * p**4 > value.denominator * (p*p + q-1)**2


def gram(q, factor):
    """Redundant check using Ramanujan sums, without the odd/even split."""
    m = q*factor
    g = [i for i in range(1, m//2) if gcd(i, m) == 1]
    f = [ramp(m, i) for i in range(m)]
    h = [0]*m
    for t, mu in ((m, 1), (m//2, -1), (factor, -1), (factor//2, 1)):
        z = [sum(f[r::t]) for r in range(t)]
        for u in g:
            h[u] += t*mu*sum(z[r]*z[u*r % t] for r in range(t))
            h[-u] = h[u]
    return det([[h[u*pow(v, -1, m) % m] for v in g] for u in g])


def isprime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def exercise(limit, check_gram):
    cases = hits = squares = 0
    # An explicit order-two pivoting test and a singular case.
    assert det([[0, 2], [3, 1]]) == -6
    assert det([[2, 3], [4, 6]]) == 0
    for q in range(7, limit+1, 6):
        if not isprime(q):
            continue
        val = ratio(q)
        if q == 7:
            assert val == Fraction(1296, 1183)
        if q <= check_gram:
            assert val == Fraction((1 << (4*(q-1))) * gram(q, 2)**2, gram(q, 4))
        yes = decision(q, val)
        assert val > 1 and yes == isprime(2*q-1), (q, val, yes)
        cases += 1
        hits += yes
        squares += isqrt(2*q-1)**2 == 2*q-1
    print(f"determinant q<={limit} cases={cases} hits={hits} squares={squares} gram<={check_gram}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=211)
    parser.add_argument("--gram", type=int, default=67)
    args = parser.parse_args()
    exercise(args.limit, args.gram)
