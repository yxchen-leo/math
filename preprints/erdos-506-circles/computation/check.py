"""Exact example and inequality checks for Erdős 506. Python 3.9+, standard library.

A stored pair (a,b) represents (a*sqrt(D),b). The triangle and centre are
as in Cambie–Paliy–Wrona, arXiv:2610.18918, Fig. 1. The eight-point set is
mzn's example at https://www.erdosproblems.com/forum/thread/506#post-8504.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, gcd


def answer(n):
    if n < 4:
        raise ValueError("No admissible configuration")
    return {6: 8, 7: 11, 8: 17}.get(n, 1 + comb(n - 1, 2) - (n - 1) // 2)


def det(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1])
            - a[1] * (b[0]*c[2] - b[2]*c[0])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def equation(rows):
    # Primitive integer normal of the three rows. Leading zero means a line.
    v = [(-1)**i * det(*(r[:i] + r[i+1:] for r in rows)) for i in range(4)]
    divisor = gcd(*v)
    assert divisor > 0
    if next(x for x in v if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in v)


def count(d, points, verbose=False):
    n = len(points)
    assert d > 0 and len(set(points)) == n
    rows = [(d*a*a + b*b, a, b, 1) for a, b in points]
    hits = Counter(equation([rows[i] for i in tri])
                   for tri in combinations(range(n), 3))
    lines, circles = [], []
    for eq, multiplicity in hits.items():
        support = tuple(i for i, r in enumerate(rows)
                        if sum(x*y for x, y in zip(eq, r)) == 0)
        assert 3 <= len(support) < n
        assert multiplicity == comb(len(support), 3)
        (circles if eq[0] else lines).append(support)
    assert sum(comb(len(b), 3) for b in lines + circles) == comb(n, 3)
    assert len(circles) == answer(n)
    print(f"n={n}: {len(circles)} circles, "
          f"by size {dict(sorted(Counter(map(len, circles)).items()))}, "
          f"lines {dict(sorted(Counter(map(len, lines)).items()))}")
    if verbose:
        for name, blocks in (("lines", lines), ("circles", circles)):
            print("  ", name, " ".join("".join(map(str, b)) for b in sorted(blocks)))


def witnesses():
    triangle = [(0, -6), (0, 6), (6, 0), (0, 0), (3, -3), (3, 3)]
    eight = [(s*a, b) for a, b in [(12, -12), (4, -12), (6, 18), (3, 3)]
             for s in (-1, 1)]
    cross = [(0, 0), (5, 0), (-5, 0), (0, 5), (0, -5)]
    count(1, cross[:4])
    count(1, cross)
    count(3, triangle, True)
    count(3, triangle + [(2, 0)], True)
    count(15, eight, True)
    count(1, cross + [(s*3, t*4) for s in (-1, 1) for t in (-1, 1)])


def rich(n, k):
    r = n-k
    return 1 + r*comb(k, 2) - comb(r+1, 2)*(k//2)


def check_ranges():
    # These checks only test the numerical consequences of incidence estimates.
    # The small orders 9..12 require separate lower-bound results.
    for n, first_k in [(6, 5), (7, 5), (8, 5), (9, 6), (10, 7),
                       (11, 7), (12, 7), (13, 7), (14, 8)]:
        assert all(rich(n, k) >= answer(n) for k in range(first_k, n))
    assert 12*276 + 289 > 60*60
    assert 14*Fraction(47, 9) > answer(14)
    assert [rich(14, k) for k in range(8, 13)] == [85, 121, 131, 136, 115]
    for n in range(15, 394):
        q = n-1
        num = n*(q*q-q+18) + (q-3)*(q-6)
        assert Fraction(num, 36) > answer(n)
        for k in range(3, n):
            if 3*(k-1) >= 2*q:
                assert (rich(n, k) == answer(n) if k == n-1 else rich(n, k) > answer(n))
    print(f"Incidence arithmetic OK. Formula at n=393 gives {answer(393)}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active")
    witnesses()
    check_ranges()
