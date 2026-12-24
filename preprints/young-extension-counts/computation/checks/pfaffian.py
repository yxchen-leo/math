"""Virtual shifted Schur sums by minor summation. Python 3, exact arithmetic.

Input is a list [0, P_1, ..., P_h] of shifted powers. Missing higher
powers need not be supplied. The method works off the Young lattice.
"""
from fractions import Fraction as Q
from math import comb, prod


def power_sums(lam, h):
    """Return [0, ..., P_h] for a partition, via its Frobenius coordinates."""
    d = sum(a > i for i, a in enumerate(lam))
    a = [2*(lam[i]-i)-1 for i in range(d)]
    b = [1-2*(sum(x > i for x in lam)-i) for i in range(d)]
    return [0] + [Q(sum(x**j for x in a)-sum(x**j for x in b), 2**j)
                  for j in range(1, h+1)]


def falling_relation(p, n):
    """F(X) = (X)_n + sum_{j<n} c[j] (X)_j, X_i=lambda_i+n-i.
    Return -c so the next falling power can be reduced modulo F.
    """
    assert len(p) >= n+1
    shift = Q(2*n-1, 2)
    w = [0]
    for k in range(1, n+1):
        w.append(sum(i**k for i in range(n)) +
                 sum(comb(k, j) * shift**(k-j) * p[j] for j in range(1, k+1)))
    f = [1]
    for i in range(1, n+1):
        f.append(-Q(sum(f[i-j]*w[j] for j in range(1, i+1)), i))
    # Horner with X (X)_j = (X)_{j+1}+j (X)_j.
    v = [1]
    for a in f[1:]:
        v = [a]+[v[j-1]+j*v[j] for j in range(1, len(v))]+[v[-1]]
    return [-x if x.denominator != 1 else -int(x) for x in v[:-1]]


def multiply(a, b, h):
    v = [0]*(h+1)
    for i, x in enumerate(a):
        if x:
            for j in range(h+1-i):
                y = b[j]
                if y:
                    v[i+j] += x*y
    return v


def inverse(a):
    """Inverse modulo t^len(a), only for series with constant term one."""
    assert a[0] == 1
    b = [1]
    for i in range(1, len(a)):
        b.append(-sum(b[j]*a[i-j] for j in range(i)))
    return b


def pfaffian(mat, h):
    """Upper triangle only. Every principal pivot has constant term one."""
    n = len(mat)
    assert not n % 2
    total = [1]+[0]*h
    for k in range(0, n, 2):
        a = mat[k][k+1]
        total = multiply(total, a, h)
        inv = inverse(a)
        for i in range(k+2, n-1):
            x = multiply(mat[k][i], inv, h)
            y = multiply(mat[k+1][i], inv, h)
            for j in range(i+1, n):
                u = multiply(x, mat[k+1][j], h)
                v = multiply(y, mat[k][j], h)
                mat[i][j] = [c-d+e for c, d, e in zip(mat[i][j], u, v)]
    return total


def series(p, h=None):
    """Compute B through h by weighted minors of a 2N-column matrix."""
    if h is None:
        h = len(p)-1
    if not h:
        return [1]
    n = h + h % 2
    p = list(p[:n+1])+[0]*max(0, n+1-len(p))
    rel = falling_relation(p, n)
    # Row i consists of the coefficients of (X)_i in (X)_m mod F
    # with their weights t^(m-i). The first n columns give the identity.
    rows = [[(i, 1)] for i in range(n)]
    v = rel
    for m in range(n, n+h):
        for i in range(m-h, n):
            if v[i]:
                rows[i].append((m, v[i]))
        v = [(i-m)*v[i] + (v[i-1] if i else 0) + v[-1]*rel[i] for i in range(n)]
    mat = [[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            a = [0]*(h+1)
            for r, x in rows[i]:
                for s, y in rows[j]:
                    power = r+s-i-j
                    if power > h:
                        break
                    if r != s:
                        a[power] += x*y if r < s else -x*y
            mat[i][j] = a
    return pfaffian(mat, h)


def logarithm(b, h=None):
    """h [t^h] log B, including an unused zeroth slot."""
    if h is None:
        h = len(b)-1
    seq = list(b)+[0]*max(0, h+1-len(b))
    z = [0]
    for k in range(1, h+1):
        z.append(k*seq[k]-sum(z[j]*seq[k-j] for j in range(1, k)))
    return z


def eval_z(p, h):
    return logarithm(series(p, h))[h]


def deletion_from_b(b):
    """Recover the down counts by reversing the normalization."""
    from math import factorial
    n = len(b)-1
    assert b[n] > 0
    return [Q(b[n-i] * factorial(i), b[n]) for i in range(n+1)]
