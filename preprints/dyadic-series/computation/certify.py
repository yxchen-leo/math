"""Certified extremal values for the periodic correction in MO 94143.

Python 3.9+ standard library. Run with python certify.py.
All intervals are closed. Each endpoint is an integer in units of 2**-160.
Only integer arithmetic is used. See README.md for the analytic estimates.
"""
from functools import lru_cache

D = 1 << 160
UNIT = (D, D)
K, R = 13, 5
PLACES = 20
SCALE = 10 ** PLACES
LOW = 62949466975834344088
HIGH = 62951249321033706247


def check(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def up(a, b):
    return -((-a) // b)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


def mulpos(a, b):
    check(a[0] >= 0 and b[0] >= 0, "mulpos expects positive intervals")
    return a[0] * b[0] // D, up(a[1] * b[1], D)


def divint(a, n):
    check(n > 0, "invalid integer divisor")
    return a[0] // n, up(a[1], n)


def divpos(a, b):
    check(a[0] >= 0 and b[0] > 0, "invalid interval quotient")
    return a[0] * D // b[1], up(a[1] * D, b[0])


def dyad(a, j):
    if j < 0:
        return divint(a, 1 << (-j))
    return a[0] << j, a[1] << j


def log_interval(x):
    # 2 atanh((x-1)/(x+1)), x in [1,2]. The omitted terms total
    # at most 3 (1/3)^81. x here and below is in units of 1/D.
    check(D <= x <= 2 * D, "log argument outside [1,2]")
    q = divpos((x-D, x-D), (x+D, x+D))
    q2 = mulpos(q, q)
    a = (0, 0)
    for j in range(40):
        a = plus(a, divint(q, 2*j+1))
        q = mulpos(q, q2)
    return 2*a[0], 2*a[1] + up(D, 3**80)


LOG2 = log_interval(2 * D)


def neg_exp_small(x):
    # Consecutive alternating Taylor sums through degrees 11 and 12.
    t = dyad((x, x), -K)
    check(0 <= t[0] <= t[1] <= D, "invalid small argument")
    term = p = UNIT
    for j in range(1, 12):
        term = divint(mulpos(term, t), j)
        p = minus(p, term) if j % 2 else plus(p, term)
    return p[0], p[1] + divint(mulpos(term, t), 12)[1]


@lru_cache(maxsize=None)
def value_and_slope(x):
    # Truncated function G = sum_{j=-K}^R p_j - R - log_2 x.
    # p_j = product_{ell=j}^R (1-exp(-2^ell x)).
    e = [neg_exp_small(x)]
    for _ in range(K + R):
        e.append(mulpos(e[-1], e[-1]))
    value = (-R*D, -R*D)
    slope = dp = (0, 0)
    p = UNIT
    for j in range(R, -K - 1, -1):
        z = e[j+K]
        a = minus(UNIT, z)
        dp = plus(mulpos(a, dp), mulpos(dyad(z, j), p))
        p = mulpos(a, p)
        value = plus(value, p)
        slope = plus(slope, dp)
    value = minus(value, divpos(log_interval(x), LOG2))
    slope = minus(slope, divpos(UNIT, mulpos((x, x), LOG2)))
    return value, slope


def scaled_slope(w, d):
    # w is a nonnegative dyadic width in units of 1/D, d can have either sign.
    return w*d[0] // (3*D), up(w*d[1], 3*D)


def enclose(a, b):
    # Cubic endpoint Hermite interpolation on [a,b]. Its Bernstein
    # coefficients enclose the interpolant by the convex hull property.
    fa, da = value_and_slope(a)
    fb, db = value_and_slope(b)
    w = b - a
    coeffs = (fa, plus(fa, scaled_slope(w, da)),
              minus(fb, scaled_slope(w, db)), fb)
    # |G^(4)| <= 21000, 21000/384 < 55. Add the uniform truncation error.
    err = up(55*w**4, D**3) + up(D, 10**24)
    return min(c[0] for c in coeffs)-err, max(c[1] for c in coeffs)+err


def certificate():
    value_and_slope.cache_clear()
    stack = [(D, 2*D, 0)]
    leaves = deepest = covered = 0
    while stack:
        a, b, depth = stack.pop()
        l, u = enclose(a, b)
        if LOW*D < l*SCALE and u*SCALE < HIGH*D:
            covered += b-a
            leaves += 1
            deepest = max(depth, deepest)
            continue
        check(depth < 60, "unresolved interval")
        m = (a+b)//2
        stack.extend([(a, m, depth+1), (m, b, depth+1)])
    check(covered == D, "incomplete dyadic cover")
    # Rational near-minimizer and near-maximizer, rounded down to dyadics.
    xm = 16393337362476138 * D // 10**16
    xp = 11591839018252066 * D // 10**16
    check(enclose(xm, xm)[1]*SCALE < (LOW+1)*D, "minimum witness failed")
    check(enclose(xp, xp)[0]*SCALE > (HIGH-1)*D, "maximum witness failed")
    print(f"PASS: {leaves} dyadic intervals, maximum depth {deepest}")
    print(f"0.{LOW} < min < 0.{LOW+1}")
    print(f"0.{HIGH-1} < max < 0.{HIGH}")


if __name__ == "__main__":
    certificate()
