"""Independent small cases for the determinant-zeta problem. Python 3.10+."""

from __future__ import annotations
from itertools import combinations_with_replacement, product
from pathlib import Path
from math import factorial
import json
import sys

PAIRS = list(combinations_with_replacement(range(4), 2))


def times(a: int, b: int) -> int:
    # Polynomial basis 1,u for F4 with u^2=u+1.
    p = (b if a & 1 else 0) ^ ((b << 1) if a & 2 else 0)
    return p ^ (7 if p & 4 else 0)


def pack(t):
    return sum(x << (2 * j) for j, x in enumerate(t))


def multiply(a, b):
    def term(i, j):
        c = times(a[i], b[j])
        return c if i == j else c ^ times(a[j], b[i])

    return pack(term(i, j) for i, j in PAIRS)


def enumeration():
    def products(q):
        linear = list(product(range(q), repeat=4))
        return {multiply(x, y) for x in linear for y in linear}

    # det [[a,c],[d,b]] = ab + cd in characteristic 2.
    assert times(2, 2) == 3 and times(2, 3) == 1
    assert all(times(a, times(b, c)) == times(times(a, b), c)
               for a, b, c in product(range(4), repeat=3))
    ground = products(2)
    extension = products(4)
    rational = {a ^ b for a in ground for b in ground}
    binary = {pack(v) for v in product(range(2), repeat=10)}
    represented = {v for v in binary if any((v ^ p) in extension for p in extension)}
    assert represented == binary and 0 in rational and rational < binary
    missing = min(binary - rational)
    # Explicit example over F4 and no representation over F2.
    forms = list(product(range(4), repeat=4))
    witness = {}
    for a in forms:
        for b in forms:
            witness.setdefault(multiply(a, b), (a, b))
    first = min(p for p in extension if p ^ missing in extension)
    (a, b), (c, d) = witness[first], witness[first ^ missing]
    assert multiply(a, b) ^ multiply(c, d) == missing
    return {
        "pairs": PAIRS,
        "nonzero_representable_over_F2": len(rational) - 1,
        "nonzero_binary_representable_over_F4": len(represented) - 1,
        "nonzero_binary_forms": len(binary) - 1,
        "absent_binary_example": [(missing >> (2 * i)) & 3 for i in range(10)],
        "over_F4": {"a": a, "b": b, "c": c, "d": d},
    }


def zeta(q: int, n: int, precision: int):
    # Count points P^n over extensions and integrate Z'/Z.
    counts = [0] + [sum(q ** (i * j) for i in range(n+1))
                    for j in range(1, precision+1)]
    z = [1]
    for j in range(1, precision+1):
        v = sum(counts[i] * z[j-i] for i in range(1, j+1))
        assert v % j == 0
        z.append(v // j)
    den = [1]
    for j in range(n+1):
        f = q ** j
        den = [u - f * v for u, v in zip(den + [0], [0] + den)]
    assert den[-1] != 0
    for j in range(precision+1):
        assert sum(a * z[j-i] for i, a in enumerate(den[:j+1])) == int(j == 0)
    return {"q": q, "m": 1 if n == 0 else 2, "denominator": den, "terms": precision+1}


def main():
    series = [zeta(q, n, 48) for q in (2, 3, 4, 5, 7, 8, 9, 11, 25) for n in (0, 9)]
    census = enumeration()
    # The normalized generic row multidegrees are m^3-2m+1 except the first.
    sample = []
    for m in range(2, 9):
        s = (m*m-1)**2
        b = m**3 - 2*m + 1
        a = b-m+1
        assert s == a+(m-1)*b
        upper = factorial(s)//(factorial(a)*factorial(b)**(m-1))
        D = upper//(2*factorial(m))
        assert 1 <= D < upper <= m**s
        sample.append([m, s, a, b, len(str(D)), D.bit_length()])
    for m in range(1, 1025):
        assert m*m <= 2**(m+1)
        assert 2+12*m**4+m**8*(m+1) <= (m+1)**9
    data = {"binary": census, "series": series, "degree_bounds": sample}
    print(census)
    print("Series checks", len(series), "through degree 48")
    print("Degree bounds (m, s, first row, other row, digits, bits)", sample)
    if "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_bytes((json.dumps(data, indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
