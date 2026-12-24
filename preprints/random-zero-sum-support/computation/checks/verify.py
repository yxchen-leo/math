"""Rational lower bounds for the support gap. No solver or floats are used."""
from fractions import Fraction as Q
from math import comb, factorial as fact, lcm
from pathlib import Path
import json


def mass(m, n):
    z = sum(comb(m+n-1, i) for i in range(m))
    return Q(z, 2**(m+n-1)) * (1-Q(m+n, comb(m+n, m)))


def charts(k, M):
    # Lower and upper endpoints of beta and the tangent to H_k at the midpoint.
    for i in range(M):
        l, r = Q(i, M), Q(i+1, M)
        t = (l+r)/2
        z = k*(1-t)/2
        def area(n):
            return sum((-1)**j * comb(k, j) * max(z-j, 0)**n
                       for j in range(k//2+1)) / fact(n)
        v = 1-2*area(k)
        slope = k*area(k-1)
        a, b = v+slope*(l-t), v+slope*(r-t)
        if b > 1:
            a = b = Q(1)
        assert l <= a <= b <= 1 and r <= b
        d = lcm(*(t.denominator for t in (l, r, a, b)))
        yield (d, *(int(t*d) for t in (l, r, a, b)))


def times(p, lin):
    # Multiply a polynomial in T by a linear polynomial, lowest degree first.
    l, r = lin
    return [l*p[0]]+[l*y+r*x for x, y in zip(p, p[1:])]+[r*p[-1]]


def row(coeff, z, num):
    # Sum_j coeff[j] num^j (z + zT)^(d-j).
    p = [coeff[-1]]
    scale = 1
    for i, c in enumerate(reversed(coeff[:-1]), 1):
        p = times(p, num)
        scale *= z
        p = [t+c*scale*comb(i, j) for j, t in enumerate(p)]
    return p


def poly(coeff, z, basic, edge):
    # Expand homogeneous degree d in the first argument. The second
    # argument (beta) is independent of the second indeterminate.
    d = len(coeff)-1
    p = [row(coeff[-1], z, basic)]
    scale = 1
    for i, c in enumerate(reversed(coeff[:-1]), 1):
        q = [[0]*(d+i+1) for _ in range(i+1)]
        for j, f in enumerate(p):
            for h in (0, 1):
                q[j+h] = [a+b for a, b in zip(q[j+h], times(f, edge[h]), strict=True)]
        g = row(c, z, basic)
        for _ in range(i):
            g = times(g, (1, 1))
        scale *= z
        for j in range(i+1):
            factor = scale*comb(i, j)
            q[j] = [a+b*factor for a,b in zip(q[j], g, strict=True)]
        p = q
    return p


def verify_k(n, L, M, mult, lam, k):
    d = L-k
    w = [[((mult*(2*k-n) if i == j == n else 0) - lam.get((i,j),0))
          *comb(i, k)*comb(j, k) for j in range(k, L+1)]
         for i in range(k, L+1)]
    # w uses the doubled objective (2k-n), restricted to positive value.
    wt = list(zip(*w))
    err = 0
    count = 0
    for D, l, r, a, b in charts(k, M if d else 1):
        plus, minus = (D+l, D+r), (D-l, D-r)
        f = poly(w, 2*D, minus, (plus, (D+a,D+b)))
        g = poly(wt, 2*D, plus, (minus, (D-a,D-b)))
        den = 2*(2*D)**(2*d)
        for i in range(d+1):
            for j in range(2*d+1):
                num = f[i][j] + g[i][j]
                if num < 0:
                    err = max(err, - (num // (den*comb(d,i)*comb(2*d,j))))
                count += 1
    return err, count


def getbound(n, lam, mult):
    return (2-n)*(Q(1,2)-mass(n,n)) + sum(c*mass(i,j) for (i,j),c in lam.items())/mult


def verify(rec):
    n, L, M, mult = (rec[t] for t in ('n','L','charts','den'))
    assert all(type(t) is int for t in (n,L,M,mult)) and 2 <= n <= L and min(M,mult)>0
    lam = {(i,j):c for i,j,c in rec['coeffs']}
    assert len(lam)==len(rec['coeffs'])
    assert all(2<=i<=L and 2<=j<=L and type(c) is int for (i,j),c in lam.items())
    total = 0
    for k in range(2,L+1):
        err, count = verify_k(n, L, M, mult, lam, k)
        assert err == 0, (n,k,err)
        total += count
    ans = getbound(n,lam,mult)
    assert ans>0 and str(ans)==rec['bound']
    print(n, 'verified',total,'coefficients, lower bound',str(ans),'at least',int(ans*100000),'/ 100000')
    return n


if __name__ == '__main__':
    path = Path(__file__).resolve().with_name('bounds.json')
    data = json.loads(path.read_text(encoding='utf-8'))
    assert [verify(z) for z in data] == list(range(3,9))
