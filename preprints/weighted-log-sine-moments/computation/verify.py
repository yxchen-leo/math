"""Exact cross-checks for the results in 证明.md.

    python verify.py --max-degree 16
    python verify.py --max-degree 16 --quadrature

Only --quadrature needs mpmath. This is a consistency test, not an input
to the Lean proofs or a numerical test of transcendence.
"""
import argparse
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm


def row(n, d):
    """M_n in the ordered basis log(2), zeta(3)/pi^2, zeta(5)/pi^4, ..."""
    out = [-Q(1, n + 1)]
    for j in range(1, (d + 1) // 2 + 1):
        r = 2 * j - 1
        factor = comb(n, r) * factorial(r)
        out.append((-1) ** (j - 1) * factor * (int(n == r) + 1 - Q(1, 4**j)))
    return out


def inverse_with_det(a):
    n = len(a)
    m = [list(r) + [Q(i == j) for j in range(n)] for i, r in enumerate(a)]
    determinant = Q(1)
    for j in range(n):
        k = next(i for i in range(j, n) if m[i][j])
        if k != j:
            m[j], m[k] = m[k], m[j]
            determinant *= -1
        pivot = m[j][j]
        determinant *= pivot
        m[j] = [t / pivot for t in m[j]]
        for i in range(n):
            if i != j:
                m[i] = [x - m[i][j] * y for x, y in zip(m[i], m[j])]
    return [r[n:] for r in m], determinant


def assert_kernel(rows):
    for j in range(1, (len(rows) - 1) // 2 + 1):
        # Apply D to (2t-1)^(2j) - 1/(2j+1).
        p = [(-1) ** i * comb(2*j, i) * (2**(i+1)-1) for i in range(2*j+1)]
        p[0] -= Q(1, 2*j+1)
        for col in zip(*rows):
            assert sum(a*b for a, b in zip(p, col)) == 0, (j, p, col)
        # A second basis attains the sparsity bound exactly.
        p = [Q(0)] * (2*j+1)
        p[0] = -Q(factorial(j)**2, factorial(2*j+1))
        for k in range(j+1):
            p[j+k] = (-1)**k * comb(j, k) * (2 - Q(1, 2**(j+k)))
        assert sum(bool(x) for x in p) == j+2
        for col in zip(*rows):
            assert sum(a*b for a, b in zip(p, col)) == 0, (j, p, col)


def primitive(v):
    g = gcd(*v)
    return [x//g for x in v] if g > 1 else v


def integral_vector(v):
    m = lcm(*(t.denominator for t in v))
    return primitive([int(t * m) for t in v])


def adjoin(basis, row_to_add):
    """Incremental exact row reduction. No divisions except by a common gcd."""
    x = row_to_add
    for j, b in basis:
        if x[j]:
            u, v = x[j], b[j]
            x = primitive([v*s - u*t for s, t in zip(x, b)])
    for j, a in enumerate(x):
        if a:
            return basis + [(j, x)]
    return basis


def all_subsets(rows):
    a = list(map(integral_vector, rows))
    counts = [0] * (len(rows[0])+1)

    def walk(first, support, basis):
        rank = len(basis)
        # At the i-th selected index (0-based), its shortest even prefix
        # ends at 2*ceil(n/2). This tests every possibly maximal excess.
        e = max([0] + [i - (n+1)//2 for i, n in enumerate(support)])
        assert rank == len(support) - e, (support, rank, e)
        assert (rank == len(support)) == all(n >= 2*i-1 for i, n in enumerate(support))
        counts[rank] += 1
        for j in range(first, len(a)):
            walk(j+1, support + [j], adjoin(basis, a[j]))

    walk(0, [], [])
    assert sum(counts) == 2**len(rows)
    print("Subsets checked =", sum(counts), "by rank =", counts)


def quadrature(rows):
    import mpmath as mp
    mp.mp.dps = 95
    print("mpmath", mp.__version__, "decimal digits =", mp.mp.dps)
    u = [mp.log(2)] + [mp.zeta(2*j+1)/mp.pi**(2*j) for j in range(1, len(rows[0]))]
    errors = []
    for n, r in enumerate(rows):
        # Directly integrate the defining function, independently of the series.
        integral = mp.quad(lambda t: t**n * mp.log(mp.sin(mp.pi*t/2)), [0, mp.mpf("0.5"), 1])
        value = mp.fsum(mp.mpf(x.numerator) / x.denominator * y for x, y in zip(r, u))
        error = abs(integral-value)
        errors.append(error)
        if n in (2, 3, 4):
            print("M_" + str(n), "=", mp.nstr(integral, 36))
    print("Max. observed absolute error =", mp.nstr(max(errors), 6))
    assert max(errors) < mp.mpf("1e-65")


def main():
    if not __debug__:
        raise RuntimeError("Use a Python interpreter with assertions enabled.")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--max-degree", type=int, default=16)
    args.add_argument("--quadrature", action="store_true")
    opt = args.parse_args()
    d = opt.max_degree
    if not 4 <= d <= 24:
        args.error("Choose a degree in 4..24. The subset check is exponential.")
    rows = [row(j, d) for j in range(d+1)]
    a = [[t / 2**(n+1) for t in rows[n][:3]] for n in [4, 3, 2]]
    b, det = inverse_with_det(a)
    print("Matrix for I_4, I_3, I_2")
    for r in a:
        print(*r)
    print("Determinant =", det)
    print("Inverse")
    for r in b:
        print(*r)
    assert det == Q(-3, 40960)
    assert b == [[-1860, 1800, -420], [Q(-1240, 3), 400, -88], [-40, Q(112, 3), -8]]
    assert_kernel(rows)
    print("Both kernel bases checked through degree", d)
    all_subsets(rows)
    if opt.quadrature:
        quadrature(rows)


if __name__ == "__main__":
    main()
