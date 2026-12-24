"""Exact Laurent data for the five-variable obstruction.

Run with Python 3.10 or later, without -O. No third-party packages are used.
--csv prints G. Each row represents an integer times i^j / 2^e, times
the monomial with exponents u1, y1, u2, y2, z. Matrix indices start at 1.

Only the finite algebraic identities are checked here. The obstruction to a
square factor uses a topological argument given in the accompanying proof.
"""
from collections import defaultdict
import sys

if not __debug__:
    raise RuntimeError("Run without -O to enable the exact checks.")

origin = (0, 0, 0, 0, 0, 0)


class Laurent:
    """A common power-of-two denominator and signed integer coefficients."""

    def __init__(self, terms, e=0):
        if type(terms) is int:
            terms = {origin: terms}
        d = {p: a for p, a in terms.items() if a}
        if not d:
            self.e, self.d = 0, {}
            return
        while e and all(a % 2 == 0 for a in d.values()):
            d = {p: a // 2 for p, a in d.items()}
            e -= 1
        self.e, self.d = e, d

    @staticmethod
    def of(x):
        if type(x) is int:
            return Laurent(x)
        assert isinstance(x, Laurent)
        return x

    def __eq__(self, other):
        o = self.of(other)
        return self.e == o.e and self.d == o.d

    def __add__(self, other):
        o = self.of(other)
        if not self.d:
            return o
        if not o.d:
            return self
        e = max(self.e, o.e)
        a = {p: v << (e - self.e) for p, v in self.d.items()}
        for p, v in o.d.items():
            a[p] = a.get(p, 0) + (v << (e - o.e))
        return Laurent(a, e)

    __radd__ = __add__

    def __neg__(self):
        return Laurent({p: -v for p, v in self.d.items()}, self.e)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, other):
        o = self.of(other)
        d = defaultdict(int)
        for (a, b, c, f, g, j), v in self.d.items():
            for (l, m, n, r, s, k), w in o.d.items():
                t = a+l, b+m, c+n, f+r, g+s, j ^ k
                d[t] += -v*w if j and k else v*w
        return Laurent(d, self.e+o.e)

    __rmul__ = __mul__

    def star(self):
        return Laurent({(-a, -b, -c, -f, -g, j): (-v if j else v)
                        for (a, b, c, f, g, j), v in self.d.items()}, self.e)


zero, one, half = Laurent(0), Laurent(1), Laurent(1, 1)
u1, y1, u2, y2, z, i = [
    Laurent({tuple(int(r == k) for r in range(6)): 1}) for k in range(6)
]
alpha, beta = 1+i, (1-i)*half
assert i*i == -1 and i.star() == -i
assert alpha.star()*alpha == 2 and alpha*beta == 1
assert all(x*x.star() == 1 for x in [u1, y1, u2, y2, z])


def eye(n):
    return [[one if a == b else zero for b in range(n)] for a in range(n)]


def adj(A):
    return [[v.star() for v in col] for col in zip(*A, strict=True)]


def mul(A, B):
    cols = list(zip(*B, strict=True))
    return [[sum((v*w for v, w in zip(row, col, strict=True)), zero)
             for col in cols] for row in A]


def add(*As):
    return [[sum(v, zero) for v in zip(*rows, strict=True)]
            for rows in zip(*As, strict=True)]


def scale(a, M):
    return [[a*v for v in row] for row in M]


def join(A, B):
    return [x+y for x, y in zip(A, B, strict=True)]


def kron(A, B):
    return [[x*y for x in a for y in b] for a in A for b in B]


def gram(M):
    return mul(adj(M), M)


def pair(u, y):
    s = -i*(u-u.star())*half
    c = (u+u.star())*half
    h = s*(1-s+(1+s)*y)*half
    k = s*c*(1-y)*half
    a = k.star()*k
    v = [[c, h.star()], [h, -c]]
    assert s*s+c*c == 1 and s.star() == s and c.star() == c
    assert v == adj(v) and gram(v) == scale(1-a, eye(2))
    b = beta*(1-u)
    # m = s/b is Laurent, even at u = 1.
    m = alpha*i*(1+u.star())*half
    assert b*m == s
    T = [[b, -(m*(1-s+(1+s)*y)*half).star()],
         [zero, m*c*(1-y)*half]]
    assert gram(T) == add(eye(2), scale(-1, v))
    f = c*c-s*s
    g = s*c*(1+y)
    assert f.star() == f and f*f+g.star()*g == 1-4*a
    return v, T, a, f, g


v1, T1, a1, f1, g1 = pair(u1, y1)
v2, T2, a2, f2, g2 = pair(u2, y2)
I, I2 = eye(4), eye(2)
K = add(kron(v1, I2), kron(I2, v2), scale(-1, I))
D = scale(2, kron(T1, T2))
assert K == adj(K)
U = [[f1+i*f2, g1], [-g1.star(), f1-i*f2]]
E = scale(beta, join(U, scale(g2, I2)) +
          join(scale(-g2.star(), I2), adj(U)))
assert gram(E) == scale(1-2*a1-2*a2, I)
assert add(gram(D), gram(E), I) == scale(2, gram(K))

c, d = half*(1+z), half*(z-1)
A = scale(alpha, add(scale(c, I), scale(d, K)))
B = scale(c, I) + scale(d, E) + scale(d, D)
V = B+A
assert gram(A) == add(gram(B), I)
assert len(V) == 16 and all(len(row) == 4 for row in V)

# Left multiplication by J changes the signs of the final four rows.
def leftJ(M):
    assert len(M) == 16
    return M[:12] + scale(-1, M[12:])


J = leftJ(eye(16))
Y = leftJ(V)
assert mul(adj(V), Y) == scale(-1, I)
G = add(J, scale(2, mul(Y, adj(Y))))
assert G == adj(G)
# The identity G J G = J reduces to the following four-by-four middle
# coefficient. This avoids expanding a large sparse square twice.
assert add(scale(4, I), scale(4, mul(adj(Y), V))) == scale(0, I)
assert leftJ(G) == add(eye(16), scale(2, mul(V, adj(Y))))

if "--csv" in sys.argv:
    print("row,column,u1,y1,u2,y2,z,j,numerator,e")
    for r, row in enumerate(G, 1):
        for t, x in enumerate(row, 1):
            for p, val in sorted(x.d.items()):
                print(r, t, *p, val, x.e, sep=",")
else:
    print("Verified both local factors, K, E, D, the signed Gram identity and G.")
    pts = [p for row in G for x in row for p in x.d]
    print("Dimension", len(G), "nonzero scalar terms", len(pts))
    print("Maximum absolute exponents", [max(abs(p[j]) for p in pts) for j in range(5)])
    print("Maximum denominator exponent", max(x.e for row in G for x in row))
