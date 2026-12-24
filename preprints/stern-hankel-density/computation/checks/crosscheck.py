"""Independent determinant tests for the classification. Standard library only."""
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Assertions required.")


def stern(n):
    a = [0, 1]
    for j in range(2, n+1):
        a.append(a[j//2] + (a[j//2+1] if j % 2 else 0))
    return a


def bareiss(m):
    """Exact determinant with pivoting. The zero leading minor at size 4 is allowed."""
    n = len(m)
    d, sign = 1, 1
    for i in range(n-1):
        if m[i][i] == 0:
            t = next((k for k in range(i+1, n) if m[k][i]), None)
            if t is None:
                return 0
            m[t], m[i] = m[i], m[t]
            sign = -sign
        pivot = m[i][i]
        for j in range(i+1, n):
            v = m[j][i]
            for k in range(i+1, n):
                m[j][k], rem = divmod(m[j][k]*pivot - v*m[i][k], d)
                assert not rem
        d = pivot
    return sign*m[-1][-1]


def valuation(t):
    return (t & -t).bit_length()-1 if t else float("inf")


def automaton(t, n):
    s = 0
    for digit in reversed(bin(n)[2:]):
        s = t[s][1+int(digit)]
    return t[s][0]


def expected(tables, k):
    if k % 4 in (2, 3):
        return 0
    assert k >= 4
    i = k//4-1
    x = automaton(tables["residue"], i)
    y = automaton(tables["pair"], i)
    w = automaton(tables["first"], i)
    assert w == int(x % 4 == 0)
    assert y == (2 if x % 4 else x)
    return min(3, valuation((x+4*(k % 4)) % 8))


def test(tables, n=94):
    a = stern(2*n+3)
    v = []
    for k in range(1, n+1):
        mat = [a[i+1:i+1+k] for i in range(k)]
        d = bareiss(mat)
        v.append(d)
        if k > 1:
            assert min(3, valuation(d) - (k-2)) == expected(tables, k), (k, d)
    assert v[:10] == [1, 1, -2, 0, 32, 16, -32, 128, 256, -2816]
    print("Direct integer determinants confirmed through", n)


def probe(tables, n=1300):
    """Infer the shifted minors by orthogonal polynomials of *unshifted* moments.

    Every leading normalization is checked exactly. If it is zero the test
    stops. Only a finite cross-check, independent of the automaton derivation.
    """
    from fractions import Fraction as Q
    from math import gcd
    s = stern(2*n+5)
    # Primitive integer multiples of the degree 2 and 3 monic polynomials.
    q, p = [-1, -1, 1], [1, -2, 0, 1]
    oldh = -2
    H = 2  # det(s(i+j)), size 3
    zeroes = []
    for k in range(3, n+1):
        h = sum(a*b for a, b in zip(s[k:], p))
        assert h and p[-1]
        d, rem = divmod((-1)**k*H*p[0], p[-1])
        assert not rem
        if not d:
            zeroes.append(k)
        assert min(3, valuation(d)-(k-2)) == expected(tables, k), k
        H, rem = divmod(H*h, p[-1])
        assert not rem
        a0 = Q(p[-2], p[-1]) + Q(sum(a*b for a, b in zip(s[k+1:], p)), h)
        b0 = Q(h, oldh)
        f = a0.denominator*b0.denominator//gcd(a0.denominator, b0.denominator)
        a1, b1 = int(f*a0), int(f*b0)
        r = [f*i-a1*j-b1*t for i, j, t in zip([0]+p, p+[0], q+[0, 0])]
        z = gcd(*r)
        q, p, oldh = p, [t//z for t in r], h
    print("Orthogonal polynomial comparison through", n, "zeroes", zeroes)


if __name__ == "__main__":
    tables = json.loads(Path(__file__).with_name("transitions.json").read_text(encoding="utf-8"))
    test(tables)
    probe(tables)
