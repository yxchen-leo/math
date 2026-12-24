"""Exact checks for the Bors--Giudici--Praeger permutation-order question.

Python 3.10+, no third-party packages. The proof does not use floating point.
Run without -O or -OO.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
import json

LIMIT = 25_000
SCALE = 10**13
TERMS = 10


def coefficients(N):
    """Coefficient recurrence for choices of one power per base prime."""
    composite = bytearray(N+1)
    a = [1] + [0]*N
    for p in range(2, N+1):
        if composite[p]:
            continue
        for j in range(p*p, N+1, p):
            composite[j] = 1
        old = a.copy()
        k = p
        while k <= N:
            for j in range(k, N+1):
                a[j] += old[j-k]
            k *= p
    return list(accumulate(a))


def near_one(a, b):
    """Enclose SCALE * log(a/b) by integers for b <= a <= 2b."""
    assert 0 < b <= a <= 2*b
    h, k = a-b, a+b
    num, den = h, k
    lower = 0
    for j in range(TERMS):
        lower += (2*SCALE*num) // ((2*j+1)*den)
        num *= h*h
        den *= k*k
    # The omitted tail is bounded by the first omitted term times
    # 1/(1-z^2) <= 9/8 for z=(a-b)/(a+b).
    A = 18*SCALE*num
    B = 8*(2*TERMS+1)*den
    return lower, lower + TERMS + (A+B-1)//B


LOG2 = near_one(2, 1)


def log_bounds(m):
    assert m > 0
    k = m.bit_length()-1
    lo, hi = near_one(m, 1 << k)
    return lo+k*LOG2[0], hi+k*LOG2[1]


def wheel():
    coprime = 0
    stats = [(0, 0)]
    for i in range(1, 211):
        coprime += int(gcd(i, 210) == 1)
        stats.append((35*coprime-8*i, i))
    assert coprime == 48
    assert max(stats)[0] == 53
    assert sum(1 for p in (2,3,5,7) for k in range(1,9) if p**k < 128) == 15
    assert sum(1 for p in (2,3,5,7) for k in range(1,9) if p**k < 256) == 17
    # The rational proof of the tail does not require a bound for pi.
    assert (Fraction(9,20) + Fraction(335,729) + Fraction(119,1580)
            < Fraction(985,1000))
    assert (Fraction(7,16) + Fraction(8,35)*Fraction(67,81)*Fraction(16,7)
            + Fraction(23,216) < Fraction(9765,10000))
    factors = [10, Fraction(25,4), Fraction(9,2), Fraction(18,5)]
    product = 2
    for p, k, h in zip((2,3,5,7), (8,5,4,3), factors):
        assert k + Fraction(72*16,7*p**(k-1)*(p-1)) <= h
        product *= h
    assert product == 2025
    assert 27**23 > 2025**3 * 10**23
    assert 22**2*1000**2 < 12*7**2*908**2
    assert 158**2 < LIMIT
    assert 908*158 + 17*700 < 984*158
    return dict(period=210, total=coprime, max_discrepancy_times_35=max(stats)[0],
                attaining=[i for z,i in stats if z == max(stats)[0]])

def digest(values):
    return sha256(''.join(f'{n} {v}\n' for n,v in enumerate(values)).encode('ascii')).hexdigest()


def verify(values):
    assert len(values) == LIMIT+1
    assert values[:10] == [1,1,2,3,4,6,6,9,11,14]
    assert values[66] == 3025 and values[60] == 2083
    # The three isolated thresholds are exact rationals. Squaring
    # preserves order because both sides of each inequality are nonnegative.
    low, mid, high = 98648, 98653, 98654
    assert 98400 < low < mid < high
    for n in range(1, LIMIT+1):
        lo, hi = log_bounds(values[n])
        assert 0 <= lo <= hi
        below = low if n not in (60,66) else (mid if n == 60 else high)
        assert (hi*100_000)**2 < n*(below*SCALE)**2, n
        if n in (60,66):
            above = mid if n == 66 else low
            assert n*(above*SCALE)**2 < (lo*100_000)**2, n
    return dict(limit=LIMIT, positive_inputs_checked=LIMIT, scale=SCALE, terms=TERMS,
                unique_maximum=66, next_largest=60,
                comparison_denominator=100_000, thresholds=[low, mid, high],
                samples={str(j):values[j] for j in [0,1,9,60,61,66,67,100,1000,25000]},
                coeff_sha256=digest(values), wheel=wheel())


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O or -OO')
    data = verify(coefficients(LIMIT))
    expected = Path(__file__).with_name('orders.json')
    if expected.exists():
        assert json.loads(expected.read_bytes()) == data
    print(json.dumps(data, indent=2))


if __name__ == '__main__':
    main()
