"""Exact Laurent calculation over Q(i, sqrt(14)), with no floating point arithmetic.

Run with python -B parimala.py. Pass --csv to emit the nonzero coefficients to stdout.
The symbols i and h satisfy i^2=-1, h^2=14, and star fixes h.
"""
from collections import defaultdict
from fractions import Fraction as Q
import sys


class Poly:
    # Keys are the exponents of x, y, i, h in that order.
    def __init__(self, terms):
        if not isinstance(terms, dict):
            terms = {(0, 0, 0, 0): Q(terms)}
        self.v = {k: c for k, c in terms.items() if c}

    @staticmethod
    def of(x):
        return x if isinstance(x, Poly) else Poly(x)

    def __add__(self, other):
        r = defaultdict(int, self.v)
        for k, v in Poly.of(other).v.items():
            r[k] += v
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.v.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        r = defaultdict(int)
        for (a, b, i, h), c in self.v.items():
            for (A, B, j, k), d in Poly.of(other).v.items():
                r[a+A, b+B, (i+j)%2, (h+k)%2] += c*d*(-1 if i*j else 1)*(14 if h*k else 1)
        return Poly(r)

    __rmul__ = __mul__

    def __eq__(self, other):
        return self.v == Poly.of(other).v

    def star(self):
        return Poly({(-a, -b, i, h): (-1)**i*c for (a, b, i, h), c in self.v.items()})


def mon(a=0, b=0, i=0, h=0):
    return Poly({(a, b, i, h): Q(1)})


x, y, I, H = mon(1), mon(b=1), mon(i=1), mon(h=1)
one, zero = Poly(1), Poly(0)
Id = one, zero, zero, one


def mul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def dagger(X):
    a, b, c, d = X
    return a.star(), c.star(), b.star(), d.star()


def det(X):
    a, b, c, d = X
    return a*d-b*c


def divlin(p, sign):
    """Divide exactly by 1 + sign*i*(x+x^-1)/2."""
    fac = one + Q(sign, 2)*I*(x+x.star())
    q, r = zero, p
    if not p.v:
        return q
    low = min(k[0] for k in p.v)
    while r.v:
        degree = max(k[0] for k in r.v)
        assert degree >= low+2, "nonzero remainder"
        leading = Poly({k: c for k, c in r.v.items() if k[0] == degree})
        term = leading*mon(-1)*(-2*sign*I)
        q, r = q+term, r-term*fac
    assert fac*q == p
    return q


if not __debug__:
    raise RuntimeError("Run without -O so that the assertions are enabled.")

f, g = Q(1, 2)*(x+x.star()), Q(1, 2)*(y+y.star())
a, b = one+I*f, one-I*f
m = a*b
u = -(g*a)-2*g*g*g*a*a
G = one+4*g*g*g*g*m, u, u.star(), one+g*g*m
assert det(G) == 1
w = Q(1, 2)*(x-x.star())
r = (4-H)*Q(1, 8)
d = one-r*m


def V(sign):
    B = Q(1, 4) + sign*r*w
    assert B.star()*B == 2*r-r*r*m
    Z = d, -a*B.star(), b*B, d
    assert mul(dagger(Z), Z) == Id and det(Z) == 1
    return Z


e, j, k, l = mul(V(1), V(-1))
E = e, y*j, y.star()*k, l
P = tuple(Q(1, 2)*z for z in (one, -y.star(), -y, one))
assert P == dagger(P) and mul(P, P) == P
assert mul(dagger(E), E) == Id and det(E) == 1
# C0 and the projection factor with their denominators cleared.
N = b-2*g*g*m, g*a*a, -2*g*b, a
assert mul(dagger(N), N) == tuple(m*z for z in G)
F = tuple(b*z+(a-b)*p for z, p in zip(Id, P))
assert mul(dagger(F), F) == tuple(m*z for z in Id)
C = tuple(divlin(divlin(z, 1), -1) for z in mul(F, mul(E, N)))
assert det(C) == 1 and mul(dagger(C), C) == G
if "--csv" in sys.argv:
    print("row,column,x_power,y_power,i_power,sqrt14_power,numerator,denominator")
    for j, z in enumerate(C):
        for key, value in sorted(z.v.items()):
            print(1+j//2, 1+j%2, *key, value.numerator, value.denominator, sep=",")
else:
    print("Exact divisibility, determinant one, and C^dagger C = G verified.")
    for j, z in enumerate(C):
        span = [(min(k[i] for k in z.v), max(k[i] for k in z.v)) for i in range(2)]
        print("C", 1+j//2, 1+j%2, "x,y", span, "terms", len({k[:2] for k in z.v}))
