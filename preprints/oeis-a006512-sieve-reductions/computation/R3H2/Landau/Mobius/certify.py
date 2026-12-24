"""Integer / Fraction certificate for the bounds on A/W. No floating point decisions."""
from fractions import Fraction as F
from math import factorial

N = 10_000
K = 10**22

def rho_bounds(upper):
    # Values are rounded outwards in units of 1/K on the mesh i/N.
    v = [K]*(N+1)
    interior = (N-1)*K
    for i in range(N+1, 13*N+1):
        if upper:  # two endpoint half-weights for the trapezoidal rule
            num, den = 2*interior+v[i-N], 2*i-1
            v.append((num+den-1)//den)
        else:  # right-endpoint sums, moving the final node to the left
            v.append(interior//(i-1))
        interior += v[i]-v[i-N+1]
    return v

def gamma_certificate():
    # H_N-log(N+1) < gamma < H_N-log(N).
    lo = F(sum(K//i for i in range(1,N+1)), K)
    hi = lo + F(N,K)
    assert hi < 10
    def series(x):
        return sum(x**k / factorial(k) for k in range(51))
    elo = series(lo)
    ehi = series(hi) + hi**51 / factorial(51)/(1-F(10,52))
    assert F(5614,10000) < N/ehi <= (N+1)/elo < F(5615,10000)

def certify():
    gamma_certificate()
    left, right = rho_bounds(False), rho_bounds(True)
    assert all(0 <= l <= r <= K for l,r in zip(left,right))
    def lo(i): return F(left[i*N],K)
    def hi(i): return F(right[i*N],K)
    def upper_at(s):
        assert (s*N).denominator == 1
        return F(right[int(s*N)],K)
    # d=1 is an atom, the rest has a density at most 1.
    S = F(1249,100)
    error = 50*upper_at(S-1)/S
    for j in range(40):
        start = 1+F(j,10)
        s = S-start-F(1,10)
        assert s > 7
        error += 50*(1-start/25)*upper_at(s-1)/(10*s)
    assert error < F(85,10**7)
    tail_lo = sum(j*lo(j) for j in (6,7,8))
    tail_hi = sum(j*hi(j) for j in (6,7,8)) + 2*hi(8)
    main_lo = F(5614,10000)*(20*lo(5)-tail_hi)
    main_hi = F(5615,10000)*(20*hi(5)-tail_lo)
    assert 0 < F(390,100000) < main_lo-error <= main_hi+error < F(393,100000)
    assert F(99999-100393-806,100000)==-F(3,250)
    assert F(100390-100001,100000)-F(3,250)==-F(811,100000)
    assert F(99999-1199,100000)==F(247,250)
    print('All rational bounds passed. Decimal readings below are for display only.')
    print('rho(5) endpoints',float(lo(5)),float(hi(5)))
    print('sieve error upper bound',float(error))
    print('C0-1 endpoints',float(main_lo),float(main_hi))
    print('A/W-1 asymptotic bounds',float(main_lo-error),float(main_hi+error))
    print('Sufficient -0.00806 W, necessary -0.00811 W, direct H2 -0.01199 W.')

if __name__ == '__main__':
    certify()
