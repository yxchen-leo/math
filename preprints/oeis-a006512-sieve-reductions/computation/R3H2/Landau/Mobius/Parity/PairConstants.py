"""Rational bound checks for the variable-multiplier reductions.
Only integers and fractions participate in inequalities.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
if not (here / 'certify.py').is_file():
    sys.path.insert(0, str(here.parent))
from certify import gamma_certificate, rho_bounds, K, N

def check():
    gamma_certificate()
    upper = rho_bounds(True)
    def rho(n, d=1):
        assert n*N % d == 0
        return Q(upper[n*N//d], K)
    gamma_lo, gamma_hi = Q(5614,10000), Q(5615,10000)
    assert Q(25,44) < Q(4,7)
    assert Q(21,22) < 1
    assert rho(21,4) < Q(1761,10**7)
    assert rho(19,2) < Q(18,10**11)
    assert Q(88,25)*rho(21,4) < Q(621,10**6)
    assert Q(44,21)*rho(19,2) < Q(1,10**9)
    e = Q(622,10**6)
    assert Q(621,10**6)+Q(1,10**9) < e
    m_lo, m_hi = Q(5175,1000), Q(5177,1000)
    assert m_lo < 11*gamma_lo-1-Q(1,10**9)
    assert 11*gamma_hi-1+Q(1,10**9) < m_hi
    b = Q(1199,100000)
    assert e+Q(218,10**5)*m_hi == Q(1190786,10**8) < b
    assert Q(244,10**5)*m_lo > b+e
    assert 1+(1+e)/m_lo < Q(1194,1000)
    print('one multiplier: sufficient 1.00218; necessary 1.00244')
    print('worst loss with R <= 1.00218:', e+Q(218,10**5)*m_hi)
    eta, d = Q(1,6400), Q(6,1000)
    v, vp, v1 = Q(494,1000), Q(496,1000), Q(509,1000)
    assert v+37*eta < Q(1,2) and 37*eta < d
    assert v1 + d < Q(17,33)
    assert d+2*vp<1 and 12*d+7*vp<4 and 20*d+19*vp<10
    assert v+v1-1 > Q(2,1000) and vp+v1-1 > Q(4,1000)
    assert 1+Q(7,10)+Q(7,10)**2/2+Q(7,10)**3/6>2
    majorant = 2*Q(7,10)**17/factorial(17)/(1-Q(7,10)**2/(18*19))
    delta = Q(1,10**15)
    assert majorant < Q(2,10**17)
    assert majorant/(1-majorant) < delta
    for w in [v,vp]:
        k0 = gamma_hi*(1+(1-w)/eta)
        assert k0<1900
        min_a=(gamma_lo*(1+(1-w)/eta)-1)**2-(gamma_hi*(v1-w)/eta)**2
        assert min_a>3_000_000
    assert delta*(2*1900+18*1900**2)<Q(1,10**6)
    assert Q(1198,100000)+Q(1,10**6)<b<b+Q(1,10**6)<Q(12,1000)
    print('two multipliers: exponents, sieve errors, and transfer checked')
    print('loss from small primes, normalized by W, at most',delta*(2*1900+18*1900**2))
    # Smooth survival function for T ~ Beta(9,9).
    moment = [Q(factorial(8+j)*factorial(8),factorial(17+j)) for j in range(3)]
    assert moment[1]/moment[0] == Q(1,2)
    assert moment[2]/moment[0]-Q(1,4)==Q(1,76)
    def J(a,b):
        return ((1-(a+b)/2)**2+(b-a)**2/76)/2
    a,b,c,d=(Q(t,10**4) for t in (4998,4999,5150,5151))
    assert a<b<Q(1,2)<c<d<Q(17,33)
    assert a+c-1==Q(148,10000)
    I = 2*J(a,b)*J(c,d)-J(c,d)**2
    kappa_lo, kappa_hi = Q(154835,10**8),Q(154947,10**8)
    assert kappa_lo < gamma_lo**4*I <= gamma_hi**4*I < kappa_hi
    assert 2*323*kappa_lo>1
    assert 2*Q(3869,1000)*kappa_hi < Q(1199,10**5) < 2*Q(3872,1000)*kappa_lo
    print('parity normalization integral',I)
    print('parity deficit coefficients: sufficient 3.869, necessary 3.872, elementary 323')

if __name__ == '__main__':
    check()
