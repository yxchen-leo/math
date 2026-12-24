"""Coefficient checks for the shifted Gegenbauer Turan problem.

Run with Python 3, standard library only. No floating point arithmetic or
external input. The universal ranges use symbolic polynomials in H,J,Z,T.
See the accompanying proof for the substitutions and cancellations.
"""
from math import comb, factorial, prod
from collections import defaultdict


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


class Poly(dict):
    """A sparse integer polynomial. Tuples store exponents of H,J,Z,T."""
    def __init__(self, d):
        if isinstance(d, int):
            if d:
                self[(0, 0, 0, 0)] = d
        else:
            super().__init__((k, v) for k, v in d.items() if v)

    def __neg__(self):
        return Poly({i: -q for i, q in self.items()})

    def __add__(self, b):
        if isinstance(b, int):
            b = Poly(b)
        r = Poly(self)
        for i, x in b.items():
            y = self.get(i, 0) + x
            if y:
                r[i] = y
            else:
                r.pop(i, None)
        return r

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, int):
            return Poly({i: q*b for i, q in self.items()})
        r = defaultdict(int)
        for (i, j, k, l), q in self.items():
            for (a, c, d, e), v in b.items():
                r[i+a, j+c, k+d, l+e] += q*v
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(isinstance(n, int) and n >= 0, "power")
        if n == 0:
            return Poly(1)
        if n == 1:
            return self
        t = self**(n//2)
        return t*t*self if n % 2 else t*t

    def deg(self, i):
        return max((k[i] for k in self), default=0)

    def coeff(self, i, d):
        return Poly({k[:i]+(0,)+k[i+1:]: v for k, v in self.items() if k[i] == d})

    def replace(self, i, p):
        t = Poly(0)
        for k in range(self.deg(i), -1, -1):
            t = t*p + self.coeff(i, k)
        return t


H, J, Z, T = [Poly({tuple(int(i == j) for j in range(4)): 1}) for i in range(4)]


def divide(p, a):
    """Exact division by T+a, independently check by multiplication."""
    check(a.deg(3) == 0, "linear divisor")
    q = Poly(0)
    r = Poly(0)
    for i in range(p.deg(3), -1, -1):
        r = p.coeff(3, i) - a*r
        if i:
            q += r*T**(i-1)
    check(not r and q*(T+a) == p, "non-exact division")
    return q


def box(p, lo):
    """Clear (1+H)^d after h=(lo+2*j*H)/(1+H)."""
    return sum(p.coeff(0, i)*(lo+2*J*H)**i*(1+H)**(p.deg(0)-i)
               for i in range(p.deg(0)+1))


records = []


def nonneg(tag, p):
    bad = [(k, v) for k, v in p.items() if v < 0]
    check(not bad, (tag, bad[:3]))
    records.append((tag, len(p)))
    print(tag, len(p))


def block(h, j, z):
    a, k, p = T+3, h+j, T+3+h+2*j

    def f(y):
        return ((h+1-y)*(h-y)*(p-1+y)*(p+y)*(j-y)*(a+j-y-1)
                * (a+2*j-2*y-1)*(a+2*j-2*y-3))

    def g(y):
        return (h+1-y)*(h-y)*(p-1-y)*(p-y)

    A = (2*(k+1)*(a+k-1)*((p-1)**2-z*z)*((h+1)**2-z*z)
         - k*(a+k)*(g(z)+g(-z)))
    return A, f(z), f(-z)


def data(h, j, mode, b):
    p0 = h+2*j+3
    numerator = 2*(h+j)**2+6*h+4*j+2+(2*h+j+1)*T
    n = (p0-b)*numerator
    d = h*j*(2*j+T)*(2*j+T+2)*(p0+T-b)*p0
    B = 2*(h-1)*j if mode == 1 else 4*j*j
    return n, d, B


def interior(mode, b):
    n, d, B = data(H, J, mode, b)
    A, f, g = block(H, J, Z)
    u = B+3*Z*(Z+2)
    v = B+3*Z*(Z-2)
    return A*d*u*v-B*n*((1+Z)*f*v+(1-Z)*g*u)


def first_pair(mode, b):
    n, d, B = data(H, J, mode, b)
    a1, x1, _ = block(H, J, 1)
    a3, x3, y3 = block(H, J, 3)
    p = divide((a1*y3+a3*x1)*(B+45)*d-4*x3*x1*B*n, 2*J)
    if b == 0:
        p = divide(p, H+2*J+3)
    return p


def last_pair(delta, b):
    h = Z+6
    s = h+delta
    j = s+2*J
    k = h+j
    r = s-2
    n, d, B = data(h, j, 1, b)
    ar, xr, yr = block(h, j, r)
    aa, _, yy = block(h, j, s)
    p = (ar*yy+aa*xr)*(B+3*r*(r-2))*d+(r-1)*yr*yy*n*B
    for i in (2*j+2, 2*k+2, 2*k+4 if delta else 2*k):
        p = divide(p, i)
    if delta:
        p = divide(p, k+3)
    return p


def middle():
    p0, f0, _ = block(H, J, 0)
    for b in (0, 1):
        n, d, _ = data(H, J, 1, b)
        # Centre term. The case b=1 cancels the factor p-1.
        u = H+2*J+3
        check((p0*d-2*f0*n)*u*(T+u-b) == b*T*p0*d, "centre")
        if b:
            nonneg("centre", divide(p0, H+2*J+2))
        v = interior(1, b)
        w = interior(2, b)
        nonneg(f"interior A {b}", v.replace(1, H+J).replace(0, H+Z+1).replace(2, Z+2))
        nonneg(f"interior B {b}", box(v, J).replace(1, J+Z).replace(2, Z+2))
        nonneg(f"interior C {b}", w.replace(0, H+2*J).replace(1, J+Z).replace(2, Z+2))
        v = first_pair(1, b)
        w = first_pair(2, b)
        nonneg(f"first A {b}", box(v, 6).replace(1, J+5))
        nonneg(f"first B {b}", w.replace(0, H+2*J).replace(1, J+5))
        nonneg(f"first C {b}", w.replace(1, Poly(3)).replace(0, H+11))
        for delta in (0, 1):
            nonneg(f"last {delta} {b}", last_pair(delta, b))


def low():
    k = H+14
    a = T+3

    def v(delta, i):
        L = k+delta
        c = 2**i*(2//factorial(i))*prod(L-r for r in range(2*i))
        return (c*prod(a+2*r for r in range(i))*prod(a+2*r for r in range(2*i))
                * prod(a+r for r in range(2*i, 8))*prod(a+r for r in range(4*i, 8))
                * prod(a+k+r for r in range(-1, delta))
                * prod(a+k+r for r in range(-1, delta+2*i)))

    def q(j):
        return sum((k+1)**2*v(0, i)*v(0, j-i)-k**2*v(-1, i)*v(1, j-i)
                   for i in range(j+1))

    x, y, z = map(q, range(3))
    nonneg("low 0", x)
    nonneg("low 2", z)
    nonneg("low 1 from degree 5", Poly({u: w for u, w in y.items() if u[3] >= 5}))
    for i in range(5):
        nonneg(f"discriminant {i}", 4*x.coeff(3, i)*z.coeff(3, i)-y.coeff(3, i)**2)


def tail(parity, indices):
    hmax = max(indices)
    m, a = H+7, T+3
    k = 2*m+parity

    def v(delta, r):
        L = k+delta
        d = (parity+delta-r)//2
        check(2*d == parity+delta-r, "parity")
        c = 2**(hmax+1+d)*(factorial(2*hmax)//factorial(r))
        return (c*prod(k+i for i in range(0, delta+1))*prod(m+i for i in range(d+1, 2))
                * prod(a+2*(m+i) for i in range(-hmax-1, d))
                * prod(a+2*(2*m+i) for i in range(-2*hmax-2, 2*d))
                * prod((a+L-r+i)*(a+2*L-2*r+i) for i in range(r)))

    def q(h):
        return ((k+1)**2*sum(v(0, r)*v(0, 2*h-r) for r in range(parity, 2*h+1, 2))
                - k**2*sum(v(-1, r)*v(1, 2*h-r) for r in range(1-parity, 2*h+1, 2)))

    nonneg(f"tail {parity} {indices}", sum(q(h) for h in indices))


def small():
    # Independently cancel the odd factors by their multiplicities.
    from collections import Counter
    a = T+3

    def vector(k):
        for i in range(k//2+1):
            exps = Counter(range(k))
            exps.update(range(k+2*i))
            exps.subtract(range(1, 2*i, 2))
            exps.subtract(range(1, 4*i, 2))
            check(min(exps.values(), default=0) >= 0, "cancellation")
            c, rem = divmod(2**i*factorial(k), factorial(i)*factorial(k-2*i))
            check(rem == 0, "integer")
            yield c*prod((a+r)**d for r, d in exps.items())*Poly(1)

    def conv(v, w, j):
        return sum((v[i]*w[j-i] for i in range(len(v)) if 0 <= j-i < len(w)), Poly(0))

    def coverage(row, left, depth, k):
        # Expand the interval via u=(left+(left+1)y)/(2^depth(1+y)).
        co = [0]*(k+1)
        for j, value in enumerate(row):
            for i in range(j+1):
                c = value*2**(depth*(k-j))*comb(j, i)*left**(j-i)*(left+1)**i
                for v in range(k-j+1):
                    co[i+v] += c*comb(k-j, v)
        if min(co) >= 0:
            return depth
        check(depth < 12, ("inconclusive", k, depth))
        return max(coverage(row, 2*left+i, depth+1, k) for i in (0, 1))

    vs = [list(vector(k)) for k in range(15)]
    for k in range(1, 14):
        x = vs[k]
        d = [(k+1)**2*conv(x, x, j)-k**2*conv(vs[k-1], vs[k+1], j) for j in range(k+1)]
        check(max(y.deg(3) for y in d) <= 4*k, "degree")
        depths = [coverage([p.get((0, 0, 0, i), 0) for p in d], 0, 0, k)
                  for i in range(4*k+1)]
        print("small", k, "interval depth", max(depths))


def main():
    small()
    low()
    middle()
    for parity, groups in enumerate(([[0], [2], [1, 2], [3], [4], [5]],
                                     [[1], [0, 1], [3], [2, 3], [4], [5]])):
        for indices in groups:
            tail(parity, indices)
    print("PASS:", len(records), "symbolic checks,", sum(n for _, n in records),
          "nonzero positive monomials, plus k=1,...,13.")


if __name__ == "__main__":
    main()
