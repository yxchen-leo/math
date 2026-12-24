#!/usr/bin/env python3
"""Verify the four short factorial identities by integer and rational arithmetic.

Search heuristics are unnecessary. This checks each coefficient table, the
periodic floor weights and the logarithmic constants. The analytic estimates
using the tables are given in the companion proof.
"""
from fractions import Fraction as F
from collections import Counter

M = 420
L = [(1,2), (2,-4), (3,-2), (4,2), (5,-2), (6,2), (10,2), (12,-2), (14,1), (15,1), (35,1), (60,1), (84,1), (420,2)]
U = [(1,1), (2,-2), (3,-1), (4,1), (6,1), (7,-1), (10,1), (12,-1), (14,1), (20,-1), (21,1), (42,-1), (420,-1)]
G = [(1,1), (2,-1), (3,-1), (5,-1), (30,1)]
V = [(1,1), (2,-1), (3,-1), (5,-1), (6,1), (7,-1), (10,1), (12,-1), (14,1), (20,-1), (30,-1), (35,1), (42,-1), (60,1), (70,-1), (84,1), (105,-1), (210,1), (420,-4)]
PRIMES = [2, 3, 5, 7]


def check(b, desc):
    if not b:
        raise ValueError(desc)


def W(t, k):
    return sum(c * (k // d) for d, c in t)


def logs(x, terms=72):
    """Enclose log(x) using the series for 2*atanh((x-1)/(x+1))."""
    h = F(x - 1, x + 1)
    check(0 <= h < 1, 'series domain')
    low = 2 * sum(h ** (2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * h ** (2*terms + 1) / ((2*terms + 1)*(1-h*h))
    return low, low+tail


def check_table(name, t, factors, interval):
    check(all(d > 0 and M % d == 0 for d, _ in t), name+' period')
    check(W(t, M) == 0, name+' drift')
    check(sum(abs(c) for _, c in t) <= 32, name+' cost')
    a = [W(t, k) for k in range(M)]
    if name == 'L':
        check(all(v <= (2 if k == 1 else 0) for k, v in enumerate(a)), name)
        check(max(a) == 2, 'tail')
    if name == 'U':
        check(all(v >= (1 if k == 1 else 0) for k, v in enumerate(a)), name)
    if name == 'G':
        check(all(v >= (1 if 1 <= k <= 5 else 0) for k, v in enumerate(a)), name)
        check(max(a) <= 1, 'G minorant')
    if name == 'V':
        check(all(v >= (1 if k > 0 else 0) for k, v in enumerate(a)), name)
    # M times the main term is an integral linear combination of log p.
    A = [0] * len(PRIMES)
    for d, c in t:
        rem = d
        for i, p in enumerate(PRIMES):
            while rem % p == 0:
                A[i] -= c*(M//d)
                rem //= p
        check(rem == 1, name+' factorization')
    check(A == factors, name+' main term')
    lower = upper = F(0)
    for p, f in zip(PRIMES, A):
        u, v = logs(p)
        lower += min(f*u, f*v) / M
        upper += max(f*u, f*v) / M
    lo, hi = interval
    check(F(lo,10**6) < lower <= upper < F(hi,10**6), name+' enclosure')
    print(name, sorted(Counter(a).items()), 'constant between',
          f'{lo}/10^6 and {hi}/10^6')


if __name__ == '__main__':
    check_table('L', L, [278,168,35,-49], (805339,805340))
    check_table('U', U, [192,96,-20,21], (588634,588635))
    check_table('G', G, [196,126,70,0], (921292,921293))
    check_table('V', V, [192,123,70,35], (1069002,1069003))
    print('All periodic weights and constants verified.')
