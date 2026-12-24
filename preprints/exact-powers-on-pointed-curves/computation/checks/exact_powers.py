"""Exact independent coefficient calculations for pointed curves.

Python 3.10 or later, no external libraries. The checks validate algebraic
identities in a finite range. They do not verify the geometric inputs.
"""

from fractions import Fraction as Q
from math import comb
from collections import defaultdict


def product(a, b, cap=None):
    size = len(a) + len(b) - 1
    c = [0] * (size if cap is None else min(size, cap + 1))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j >= len(c):
                break
            c[i + j] += x * y
    return c


def solve_dimensions(g, m):
    if g < 2 or m < 3 or 2*g % m:
        raise ValueError("require g >= 2, m >= 3 and m dividing 2g")
    return 3*g - (2*g)//m, m - 1


def intersection(g, m, e):
    """Expand the exponential separately for the two Picard bundles."""
    n, q = solve_dimensions(g, m)
    s, b = q*n + 2 - g - e, 2*g - e
    total = 0
    for i in range(g+1):
        a = n - g + i
        for j in range(g+1-i):
            k = g - i - j
            term = sum(comb(k, z)*(-m*m)**(k-z)*q**(2*z)
                       * (comb(s+z+a-1, a)-m*comb(s+z+a-2, a-1))
                       for z in range(k+1))
            total += comb(g, i)*comb(g-i, j)*m**(b+j)*term
    return total


def closed(g, m):
    n, q = solve_dimensions(g, m)
    a = [comb(q*n+1+i, i) for i in range(n+1)]
    for _ in range(g):
        a = product(a, [1, -m, m*q], n)
    return m**(2*g-1)*product(a, [1, -1, -m*q], n)[n]


def hj(q, u, top):
    """Coefficients of H(qw) or J(qw)."""
    f = [comb(3*q-u, j) for j in range(min(top, 3*q-u)+1)]
    return product([1, 1-q, q*q], f, top)


def changed(g, m):
    """Substitute t=q w so all polynomials have integral coefficients."""
    n, q = solve_dimensions(g, m)
    H, J = hj(q, 1, n), hj(q, 2, n)
    a = [1]
    for _ in range(g-1):
        a = product(a, H, n)
    b = product(a, H, n)
    c = product(a, J, n)
    return m**(2*g-1)*(b[n] - q*b[n-1] + q*c[n-1] - q*q*c[n-2])


def intervals(q, u):
    """Perform the nonnegative interval decomposition with rational weights."""
    d = 4 if u == 2 else (5 if q < 4 else 6)
    r = [Q(x, q**i) for i, x in enumerate(hj(q, u, 3*q+2))]
    out = {}
    for i in range(d//2+1):
        w = r[i]
        if w < 0:
            raise ArithmeticError("interval test")
        if w:
            out[i, d-i] = w
            for j in range(i, d-i+1):
                r[j] -= w
    for j, x in enumerate(r):
        if x < 0 or (x and 2*j <= d):
            raise ArithmeticError("remainder test")
        if x:
            out[j, j] = x
    return out


def cg(a, b, n):
    """Clebsch-Gordan products. Ignore intervals starting above degree n."""
    r = defaultdict(Q)
    for (i, j), u in a.items():
        for (s, t), v in b.items():
            for k in range(min(j-i, t-s, n-i-s)+1):
                r[i+s+k, j+t-k] += u*v
    return r


def tensor(g, m):
    n, q = solve_dimensions(g, m)
    h = intervals(q, 1)
    a = defaultdict(Q, h)
    for (i, j), w in intervals(q, 2).items():
        a[i+1, j+1] += w
    for _ in range(g-1):
        a = cg(a, h, n)
    z = 0
    for (i, j), w in a.items():
        if i + j < 2*n or w <= 0:
            raise ArithmeticError("interval product")
        if i == n:
            z += w
    return m**(2*g-1)*q**n*z


def interpolation():
    """Polynomial identities from consecutive values by exact interpolation."""
    tests = [(1, 4, 2, 8, 3, [7,70,221,214]),
             (1, 5, 1, 20, 4, [23,278,1133,1638,320]),
             (1, 6, 0, 80, 5, [109,1685,9805,25835,27686,5200]),
             (2, 3, 1, 2, 3, [2,7,9,4]),
             (2, 4, 0, 8, 4, [19,110,229,186,40])]
    for u, i, j, c, deg, expected in tests:
        # After the displayed scaling the degree is at most i by the
        # binomial formula. Use i+1 distinct values to determine it.
        co = [Q(0)]*(i+1)
        for z in range(i+1):
            q = z + (4 if u == 1 else 2)
            a = hj(q, u, i)
            value = c*q**deg*(Q(a[i], q**i) - Q(a[j], q**j))
            basis = [value]
            for k in range(i+1):
                if k != z:
                    basis = product(basis, [Q(-k, z-k), Q(1, z-k)])
            co = [a + b for a, b in zip(co, basis)]
        if co != list(reversed(expected)) + [0]*(i+1-len(expected)):
            raise ArithmeticError((u, i, co))
    print("Five polynomial comparisons reproduced")


def verify(max_g=16):
    interpolation()
    checked = cg_tests = 0
    for g in range(2, max_g+1):
        for m in range(3, 2*g+1):
            if 2*g % m:
                continue
            n, q = solve_dimensions(g, m)
            a, b = (intersection(g, m, e) for e in (0, 1))
            v = a - q*b
            if not (v > 0 and v == closed(g, m) == changed(g, m)):
                raise ArithmeticError((g, m))
            checked += 1
            if g <= 6:
                if v != tensor(g, m):
                    raise ArithmeticError(("tensor", g, m))
                cg_tests += 1
                print(g, m, n, q*n + 1, v)
            if (g, m) == (2, 4) and (a, b, v) != (309504, 51200, 155904):
                raise ArithmeticError("genus two")
    print("Three integer computations agree for", checked, "pairs through genus", max_g)
    print("Direct interval products also agree for", cg_tests, "pairs through genus", min(max_g, 6))


if __name__ == "__main__":
    verify()
