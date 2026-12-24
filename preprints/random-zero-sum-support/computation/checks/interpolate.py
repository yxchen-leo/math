"""Independent verification by evaluating on integer grids and interpolation."""
from fractions import Fraction as F
from math import comb, factorial as fac, prod
from pathlib import Path
import json


def interpolate(values):
    # Newton forward differences. Output = degree! times power coefficients.
    n = len(values) - 1
    old = values
    basis = [1]
    ans = [0]*(n+1)
    for j in range(n+1):
        factor = old[0]*(fac(n)//fac(j))
        for i, c in enumerate(basis):
            ans[i] += c*factor
        basis = [x-j*y for x, y in zip([0]+basis, basis+[0])]
        old = [y-x for x, y in zip(old, old[1:])]
    return ans


def tangent(k, t, u):
    # H_k(t) + (u-t)*H_k'(t), using the truncated powers in (1-t-2j/k).
    h = F(1)
    for j in range(k+1):
        z = 1-t-F(2*j, k)
        if z > 0:
            h -= (F(2*(-1)**j*comb(k,j)*k**k, fac(k)*2**k) *
                  (z**k-k*z**(k-1)*(u-t)))
    return h


def at(k, d, rect, endpoints, s, t):
    p, q, a, b, scale = endpoints
    beta = p+t*q
    alpha = beta+s*(a+t*b)
    u = (1+t)*scale
    v = u*(1+s)
    # Simultaneously clear all denominators for the two W terms.
    pairs = [(v+alpha, u-beta), (v-alpha, u+beta)]
    def powers(w, z):
        return [w**i * (2*z)**(d-i) for i in range(d+1)]
    f, g = [(powers(w,v), powers(z,u)) for w,z in pairs]
    return sum(c*(f[0][i]*f[1][j]+g[1][i]*g[0][j]) for i,j,c in rect)


def count_ok(rec):
    n, L, M, C = map(rec.get, ['n','L','charts','den'])
    total = 0
    for k in range(2,L+1):
        d = L-k
        rect = [(m-k,l-k,-c*comb(m,k)*comb(l,k))
                for m,l,c in rec['coeffs'] if min(m,l)>=k]
        if k <= n:
            rect.append((n-k,n-k,(2*k-n)*C*comb(n,k)**2))
        for idx in range(M if d else 1):
            l,r = F(idx,M),F(idx+1,M)
            middle = (l+r)/2
            a,b = tangent(k,middle,l), tangent(k,middle,r)
            if b > 1:
                a = b = F(1)
            assert l <= a <= b <= 1 and r <= b
            scale = prod(x.denominator for x in (l,r,a,b))
            endpoints = (*(int(x*scale) for x in (l,r,a,b)), scale)
            rows = [interpolate([at(k,d,rect,endpoints,s,t) for t in range(2*d+1)])
                    for s in range(d+1)]
            for column in zip(*rows):
                coefs = interpolate(column)
                assert min(coefs) >= 0, (n,k,idx)
                total += len(coefs)
    return total


def positive(m, l):
    # Probability of reaching l successes before m failures in fair coin tossing.
    return sum(F(comb(l+i-1,i), 2**(l+i)) for i in range(m))


def pure(m, l):
    # Expand (1-u)^(l-1) and integrate the monomials from 1/2 to 1.
    return m*l*sum((-1)**j*comb(l-1,j)*(1-F(1,2**(m+j)))/(m+j)
                   for j in range(l))


if __name__ == '__main__':
    rows = json.loads(Path(__file__).with_name('bounds.json').read_bytes())
    assert [r['n'] for r in rows] == list(range(3,9))
    for rec in rows:
        n = rec['n']
        result = (2-n)*pure(n,n) + sum(F(c,rec['den'])*(positive(m,l)-pure(m,l))
                                        for m,l,c in rec['coeffs'])
        assert result == F(rec['bound']) and result > 0
        print(n, count_ok(rec), result)
