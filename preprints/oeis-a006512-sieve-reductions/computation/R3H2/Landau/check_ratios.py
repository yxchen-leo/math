"""Rational certificates for constants, followed by independent finite checks.

Run with Python 3. No external library is needed. The finite checks provide
no information about the unbounded subsequence in R3.H2.
"""
from fractions import Fraction as F
from math import isqrt, log, prod


def certify():
    # log(2) = 2 atanh(1/3).  Upper-bound the remainder geometrically.
    n = 12
    lo = sum(F(2, (2*j+1)*3**(2*j+1)) for j in range(n+1))
    hi = lo + F(9, 4*(2*n+3)*3**(2*n+3))

    def alt(m):
        return sum(F((-1)**(j+1), j) for j in range(1, 2*m+1))

    def coeff(m):
        return F(1, 2**(2*m+1)*(2*m+1))

    low = sum((lo+alt(m))*coeff(m) for m in range(n+1))
    upper = sum((hi+alt(m))*coeff(m) for m in range(n+1)) + F(4,3)*2*hi*coeff(n+1)
    assert F(406091632,10**9) < low < upper < F(406091635,10**9)
    assert 4*upper < F(1625,1000)
    assert F(7,2) < F(3501,1000)
    assert F(3501,1000) + 10*F(1625,1000) < 20*F(247,250)
    assert F(18,3) - F(250,77) > 0
    # rho(1.5)=1-log(1.5), rho(2)=1-log(2). Convexity and two
    # half-length trapezoids bound rho(v) from the previous two values.
    assert lo > F(69,100)
    assert F(2,5) == 2 * (F(3,2)-1)/(F(3,2)+1)
    r = [F(3,5), F(31,100)]
    for i in range(5,11):
        r.append((r[-2]+2*r[-1])/(2*i-1))
    assert r[-1] == F(20981,41570100)
    # gamma >= 11/6-log(4) > log(3/2) since exp(11/6)>6.
    from math import factorial
    assert sum(F(11,6)**k/factorial(k) for k in range(6)) > 6
    assert (F(40,3)+F(250,77))*r[-1] < F(84,10000)
    assert F(2,1)/F(999,1000) > F(2001,1000)
    assert F(2,1)/F(501,1000) < F(3999,1000)
    assert F(999-501,1000) - F(3,1000) > F(247,500)
    assert 2000 * 20001**5 < 2001 * 20000**5
    assert (F(989,1000) + F(247,250))*F(2001,4000) < F(989,1000)
    print('I3 interval: 0.406091632 < I3 < 0.406091635 (exact rational checks)')
    print('20*0.988 - (3.501+10*1.625) =', 20*F(247,250)-F(3501,1000)-10*F(1625,1000))
    print('short-part lower bound coefficient above 1, in units rho(5):', F(18,3)-F(250,77))
    print('rho(5) upper bound:', r[-1], 'and limsup(short/W) < 1.0084')


def primes_through(x):
    a = bytearray([1]) * (x+1)
    a[:2] = bytes(2)
    for p in range(2,isqrt(x)+1):
        if a[p]:
            a[p*p::p] = bytes((x-p*p)//p+1)
    return a


def check(z):
    x = z**5
    is_prime = primes_through(x)
    small = [r for r in range(2,isqrt(x)+1) if is_prime[r]]
    s = t = b = 0
    short = long = pos = neg = target = 0.
    for n in range(x//2+1,x+1):
        if not is_prime[n-2]:
            continue
        u = n
        factors = []
        sf = True
        for r in small:
            if r*r > u:
                break
            if u % r == 0:
                factors.append(r)
                u //= r
                while u % r == 0:
                    sf = False
                    u //= r
        if u > 1:
            factors.append(u)
        if factors[0] > z:
            s += 1
            m = sum(1 for r in factors if r*r <= x)
            b += (m in (2,3))
        if is_prime[n]:
            t += 1
            target += log(n-2)*log(n)
        if not sf or factors[0]**5 <= z:
            continue
        assert len(factors) <= 24
        divisors = [(1,1)]
        for r in factors:
            divisors += [(d*r,-mu) for d,mu in divisors]
        for d,mu in divisors:
            value = mu*log(n-2)*log(n//d)
            if d <= z:
                short += value
            else:
                long += value
                pos += max(value,0.)
                neg += max(-value,0.)
                if value != 0:
                    assert not is_prime[n] and (n//d)**5 > z
    assert abs(target-short-long) < 1e-9*max(1.,target)
    assert abs(long-(pos-neg)) < 1e-9*max(1.,pos+neg)
    # Check every possible prime pair in the log band via exact integer
    # inequalities. Nonzero p outside this small interval cannot qualify.
    selected = 0
    for q in range(2,x+1):
        if not is_prime[q]:
            continue
        for p in range(max(2,q-4),q):
            if is_prime[p] and x*p + 2*q <= x*q < x*p+4*q:
                assert q-p == 2 and x//2 < q
                selected += 1
    assert selected == t
    return z, s, t, b, 20*t-s-10*b, *(round(v,5) for v in (target,short,long,pos,neg))


if __name__ == '__main__':
    certify()
    print('z S T B 20T-S-10B detector short long positive negative')
    for z in (2,3,4,5,8,10,12,16,20):
        print(*check(z))
