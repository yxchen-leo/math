"""Exact counterexample to replacing R_V by Unif[0,m] in the one-ray bound."""
from fractions import Fraction as F
from functools import cache

U = {-10: F(1,18), 9: F(4572,4842), 278: F(1,4842)}
V = {-9: F(2,19), 10: F(17,19)}
m, n, K = 8, 20, 30
for law in (U, V):
    assert sum(law.values()) == 1 and all(p > 0 for p in law.values())
    assert sum(p*x for x,p in law.items()) == m
    assert sum(p*(x-m)**2 for x,p in law.items()) == 34

@cache
def prob(x, h):
    if h == 0:
        return F(x >= 0)
    if x < -10*h:
        return F(0)
    if x >= 0:
        return sum(p*prob(x-u, h-1) for u,p in U.items())
    return sum(p*prob(x+v, h-1) for v,p in V.items())

hist = {0: F(1)}
d = [F(0)]
for _ in range(K):
    new = {}
    for h,p in hist.items():
        for u,r in U.items():
            j = max(0, h-u)
            new[j] = new.get(j, F(0)) + p*r
    hist = new
    assert sum(hist.values()) == 1
    d.append(sum(i*p for i,p in hist.items()))
rhs = sum((d[k]-d[k-1])*(2*prob(0,n-k)-1) for k in range(1,n+1))
pref = [F(0)]
for k in range(K*10+m):
    pref.append(pref[-1]+prob(k,n))
lhs = sum(p*sum(pref[h+k]+pref[h+k+1] for k in range(m)) for h,p in hist.items())/(2*m)
t = F(7,8)
rho = sum(p*t**min(x,10) for x,p in U.items())
assert 0 < rho < 1
err = 10*rho**(K+1)/(1-rho)
assert err < F(1,10**8)
assert lhs+err < F(574,1000) < F(579,1000) < rhs
print('OK, m = 8, variance = 34, n = 20')
print('Integrating with the uniform residual and truncated drawdown gives', float(lhs))
print('Upper bound on the truncation error', float(err))
print('Signed correction', float(rhs))
print('All comparisons were exact rational computations.')
