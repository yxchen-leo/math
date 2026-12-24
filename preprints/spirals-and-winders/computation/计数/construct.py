"""Construct irreducible integer polynomials with a prescribed number of
constructible complex roots.  All real roots of the output are positive.

See ../计数的显式构造.md for the proof. Coefficients are always in ascending
order.  The standard library suffices. No floating point, factorization
oracle, or precomputed data are used.
"""
import argparse
from functools import lru_cache
from itertools import count
import json
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run without -O to preserve consistency checks.")


def primes_of(m):
    for j in range(2, isqrt(m) + 1):
        if m % j == 0:
            yield j
            while m % j == 0:
                m //= j
    if m > 1:
        yield m


def conductor(k, b):
    for t in count(1):
        ell = 1 + 2*k*t
        if ell in (3, 5, b):
            continue
        if all(ell % j for j in range(2, isqrt(ell) + 1)):
            return ell


def generator(ell):
    ps = tuple(primes_of(ell - 1))
    return next(z for z in range(2, ell)
                if all(pow(z, (ell-1)//p, ell) != 1 for p in ps))


class Periods:
    """Integral Gaussian period basis in the real cyclic field of degree k."""

    def __init__(self, k, ell):
        self.k, self.ell = k, ell
        d = self.d = (ell - 1)//k
        a = self.a = generator(ell)
        self.unit = tuple([-1] * k)
        self.e = (1,) + (0,) * (k-1)
        where = [-1]*ell
        cosets = [[] for _ in range(k)]
        for j in range(ell-1):
            t = pow(a, j, ell)
            where[t] = j % k
            cosets[j % k].append(t)
        assert all(len(s) == d for s in cosets) and where[ell-1] == 0
        self.frob3 = where[3 % ell]
        # Only the k products e_0 e_j need to be tabulated.
        self.table = []
        for j in range(k):
            coeff = [0]*ell
            for u in cosets[0]:
                for v in cosets[j]:
                    coeff[(u+v) % ell] += 1
            row = []
            for c in cosets:
                assert all(coeff[u] == coeff[c[0]] for u in c)
                row.append(coeff[c[0]] - coeff[0])
            row = tuple(row)
            assert -sum(row) == ell*(j == 0)-d
            self.table.append(row)
        assert self.mul(self.unit, self.e) == self.e

    def mul(self, x, y, mod=None):
        k = self.k
        out = [0] * k
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    if b:
                        w = a*b
                        for t, v in enumerate(self.table[(j-i) % k]):
                            out[(t+i) % k] += v*w
        if mod:
            return tuple(v % mod for v in out)
        return tuple(out)

    def power_mod(self, x, n, m):
        y = self.unit
        while n:
            if n % 2:
                y = self.mul(x, y, m)
            x = self.mul(x, x, m)
            n //= 2
        return tuple(v % m for v in y)

    def polynomial(self, x):
        """The norm of X-x via power sums and Newton identities."""
        assert len({x[i:]+x[:i] for i in range(self.k)}) == self.k
        h, traces, desc = self.unit, [self.k], [1]
        for j in range(1, self.k+1):
            h = self.mul(h, x)
            traces.append(-sum(h))
            a = -sum(desc[j-i] * traces[i] for i in range(1, j+1))
            assert a % j == 0
            desc.append(a//j)
        h = (0,)*self.k
        for a in desc:
            h = tuple(v-a for v in self.mul(h, x))
        assert h == (0,)*self.k
        return tuple(desc[::-1])

    def seed(self, b):
        if b == 4:
            a = self.power_mod(self.e, 3**self.k - 3, 3)
            # Balanced representatives of residues modulo 3.
            v = tuple(x if x < 2 else -1 for x in a)
            x = tuple(-30 + 25*y + 75*z for y,z in zip(v,self.e))
            assert all((t+5) % 25 == 0 for t in x)
            assert all((t-y) % 3 == 0 for t, y in zip(x, a))
            return x, 75
        return tuple(2-b + b*b*t for t in self.e), b*b


def add(p, q, scale=1):
    out = list(p) + [0] * max(0, len(q)-len(p))
    for j, a in enumerate(q):
        out[j] += scale*a
    return tuple(out)


def mul(p, q):
    out = [0] * (len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i+j] += x*y
    return tuple(out)


def compose_scaled(P, F, r):
    """Return r^degree(P) * P(F/r)."""
    A = (P[-1],)
    for j, a in enumerate(P[-2::-1], start=1):
        A = add(mul(A, F), (a*r**j,))
    return A


def shift(P, h):
    return compose_scaled(P, (h,1), 1)


def angle_poly(d):
    u, v = (2,), (0,1)
    for _ in range(1, d):
        u, v = v, add((0,)+v, u, -1)
    return v


def variations(seq):
    s = [1 if x > 0 else -1 for x in seq if x]
    return sum(a != b for a, b in zip(s, s[1:]))


def less(P, A, r):
    """For a real-rooted polynomial count roots strictly below A/r.

    Descartes' rule is exact when all roots are real.
    """
    return variations(compose_scaled(P, (A,-1), r))


def threshold(P, H, M, left):
    """Choose A=0 mod M, r=D=1 mod M with exactly left conjugates < A/r."""
    k = len(P)-1
    assert 0 <= left <= k
    r = 1
    while True:
        bound = H*r//M+1
        if left == 0:
            a = -bound
        elif left == k:
            a = bound
        else:
            lo, hi = -bound, bound
            while lo+1 < hi:
                mid = (lo+hi)//2
                if less(P, mid*M, r) < left:
                    lo = mid
                else:
                    hi = mid
            a = hi
        A = a*M
        if less(P, A, r) == left and compose_scaled(P, (A,1), r)[0] != 0:
            D = ((r*H+abs(A)+M-1)//M)*M+1
            assert r*H+abs(A) < D and r % M == D % M == 1
            return A,r,D
        r = 2*r+M-1


def block_size(n, g):
    if not (1 <= n and 0 <= g <= n):
        raise ValueError("Require 1 <= n and 0 <= g <= n.")
    if g == n:
        return 1
    h = gcd(n,g)
    if h < 3:
        raise ValueError("No such polynomial: the gcd is below three and g < n.")
    return next((p for p in primes_of(h) if p % 2), 4)


@lru_cache(maxsize=64)
def field(k, b):
    return Periods(k, conductor(k,b))


def build(n, g):
    b = block_size(n, g)
    k, h = n//b, g//b
    R = field(k,b)
    out = dict(n=n, g=g, block_size=b, blocks=k, conductor=R.ell, primitive_root=R.a)
    if b == 1:
        sh = R.d+1
        P = R.polynomial(R.e)
        f = shift(P, -sh)
        out.update(shift=sh, real_roots=n, period_polynomial=P)
    else:
        beta,M = R.seed(b)
        P = R.polynomial(beta)
        H = R.d*sum(map(abs,beta))
        left = k-h if b == 4 else h
        A,r,D = threshold(P,H,M,left)
        if b == 4:
            # (X-5)^2 (X^2+10X-90) + delta = 0.
            Q = (-2250,1150,-165,0,1)
            assert Q == mul((25,-10,1),(-90,10,1))
            F = add((A,),Q,-D)
            sh = 21
            real = 4*h + 2*(k-h)
        else:
            # C_b(X)-2 = delta.
            Q = add(angle_poly(b),(-2,))
            F = add((A,),Q,D)
            sh = 3
            real = b*h + k-h
        f = compose_scaled(P, shift(F,-sh), r)
        out.update(shift=sh, real_roots=real, beta=beta, period_polynomial=P,
                   modulus=M, A=A, r=r, D=D, conjugates_below_cut=left)
    content = gcd(*f)
    if f[-1] < 0:
        content = -content
    f = tuple(v//content for v in f)
    assert len(f) == n+1 and f[-1] > 0 and f[0] != 0 and gcd(*f) == 1
    out["coefficients_ascending"] = f
    return out


def pretty(p):
    a = []
    for j in range(len(p)-1,-1,-1):
        v = p[j]
        if not v:
            continue
        s = (" - " if a else "-") if v < 0 else (" + " if a else "")
        if j == 0 or abs(v) != 1:
            s += str(abs(v))
        if j:
            s += "X" if j == 1 else "X^"+str(j)
        a.append(s)
    return "".join(a)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int,help="degree")
    cli.add_argument("g",type=int,help="number of roots in P(i)")
    cli.add_argument("--json",action="store_true")
    args = cli.parse_args()
    try:
        result = build(args.n,args.g)
    except ValueError as e:
        cli.error(str(e))
    if args.json:
        print(json.dumps(result,indent=2))
    else:
        print(pretty(result["coefficients_ascending"]))
        print("degree",args.n,"real",result["real_roots"],"constructible",args.g)
