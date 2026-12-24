"""Exact spot checks against the coordinate formulas for MO 492460.

Python 3.10+, standard library only. Run directly without -O.
Metric entries are diagonal. Use the value, gradient and Hessian of the
logarithm of each entry. Constant rescaling at the evaluation point leaves
Christoffel symbols and the (0,2) Ricci tensor unchanged.
"""
from fractions import Fraction as Q
from itertools import product


def ricci_hess(g, first, second, df, ddf):
    """First and second derivatives are for log g_aa. Return covariant tensors."""
    n = len(g)
    I = range(n)
    gamma = {}
    dg = {}
    for a, i, j in product(I, repeat=3):
        t = ((a == j) * first[a][i] + (a == i) * first[a][j]
             - (i == j) * g[i] / g[a] * first[i][a])
        gamma[a, i, j] = t / 2
        for k in I:
            v = ((a == j) * second[a][i][k] + (a == i) * second[a][j][k]
                 - (i == j) * g[i] / g[a] *
                 (second[i][a][k] + (first[i][k] - first[a][k]) * first[i][a]))
            dg[k, a, i, j] = v / 2
    ric = {}
    hess = {}
    for i, j in product(I, repeat=2):
        ric[i, j] = sum(dg[a, a, i, j] - dg[i, a, a, j] for a in I) + sum(
            gamma[a, a, d] * gamma[d, i, j] - gamma[a, i, d] * gamma[d, a, j]
            for a, d in product(I, repeat=2))
        hess[i, j] = ddf[i][j] - sum(gamma[a, i, j] * df[a] for a in I)
    return ric, hess


def log_jet(z, indices, sign):
    """log(1 + sign * sum_{i in indices} z_i^2)."""
    I = range(len(z))
    t = 1 + sign * sum(z[i]**2 for i in indices)
    assert t > 0
    d = [2 * sign * z[i] * (i in indices) / t for i in I]
    dd = [[2 * sign * (i == j and i in indices) / t - d[i] * d[j]
           for j in I] for i in I]
    return t, d, dd


def pole(v):
    z = list(map(Q, v))
    n = len(z)
    I = range(n)
    t, d, dd = log_jet(z, I, -1)
    f = -Q(3 * (n - 2), 8)
    g = [t**-3 for _ in I]
    first = [[-3 * d[i] for i in I] for _ in I]
    second = [[[-3 * dd[i][j] for j in I] for i in I] for _ in I]
    ric, hess = ricci_hess(g, first, second, [f*w for w in d],
                           [[f*w for w in r] for r in dd])
    rate = -6*(n-1)*t + Q(3*(n-2), 4)*(2*t-1)*t
    for i, j in product(I, repeat=2):
        assert ric[i, j] + hess[i, j] == (i == j) * rate * g[i]
    scalar = sum(ric[i, i] / g[i] for i in I)
    assert scalar == (n-1)*(-12*t - (n-2)*(9-3*t)*t)
    assert (scalar > -6*n*(n-1)) == any(z)


def cigars(m, v):
    z = list(map(Q, v))
    n = len(z)
    assert n >= 2*m >= 4
    I = range(n)
    a = Q(4, n-2)
    jets = [log_jet(z, [2*k, 2*k+1], 1) for k in range(m)]
    x = [1/j[0] for j in jets]
    S = sum(x)
    df = [sum(j[1][i] for j in jets) for i in I]
    ddf = [[sum(u[2][i][j] for u in jets) for j in I] for i in I]
    # Divide the metric by P^(-a) at z ONLY, a constant in differentiation.
    g = [x[i//2] if i < 2*m else Q(1) for i in I]
    first = [[a*df[i] - (jets[k//2][1][i] if k < 2*m else 0)
              for i in I] for k in I]
    second = [[[a*ddf[i][j] - (jets[k//2][2][i][j] if k < 2*m else 0)
                for j in I] for i in I] for k in I]
    ric, hess = ricci_hess(g, first, second, df, ddf)
    for i, j in product(I, repeat=2):
        assert ric[i, j] + hess[i, j] == -2*a*m*(i == j)*g[i]
        v0 = 2*a*(S-2*m) - (2*g[i] if i < 2*m else 0)
        assert ric[i, j] == a*df[i]*df[j] + (i == j)*v0*g[i]
    r = sum(ric[i, i]/g[i] for i in I)
    assert r == 4*(S-(4+a)*m)
    rho = [2*a*(S-2*m) - 2*w for w in x]
    if n == 2*m:
        assert sum(rho)/2 - (m*a-1)*r/4 == m*a*(a+3)
    else:
        assert (S-2*m) - r/4 == (2+a)*m


if __name__ == '__main__':
    assert __debug__
    for n in (5, 6, 9):
        pole([0]*n)
        pole([Q(i+1, n*n) for i in range(n)])
    for m, n in ((2, 4), (2, 5), (2, 6), (3, 6), (4, 9)):
        cigars(m, [0]*n)
        cigars(m, [Q(1, 3)]*n)
        cigars(m, [0, 0] + [Q(i, i+1) for i in range(2, n)])
        cigars(m, [Q(2*i+1, i+2) for i in range(n)])
    print("PASS: 6 pole-metric tests, 20 product tests, exact fractions.")
