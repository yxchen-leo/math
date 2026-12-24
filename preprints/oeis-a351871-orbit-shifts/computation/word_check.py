"""Backward exact congruence criterion for arbitrary repetition.
The expanding case is proved in A351871-长区块.md. A failure of the
local test is necessary even outside that case. All tests are exact.
"""
from fractions import Fraction
from math import gcd
import sys


def primefactors(n):
    n = abs(n)
    d = 2
    while d*d<=n:
        if n%d==0:
            yield d
            while n%d==0:
                n //= d
        d += 1+(d>2)
    if n>1:
        yield n


def affine(w):
    a,b,c,d,e,f = 1,0,0,0,1,0
    for g in reversed(w):
        a,b,c,d,e,f = g*d-a,g*e-b,g*f-c-g*g,a,b,c
    return a,b,c,d,e,f


def data(w):
    a,b,c,d,e,f = affine(w)
    delta = a*e-b*d
    # det(I-A) has sign opposite to lambda-1. A=B^{-1}.
    D = 1+delta-a-e
    if not D:
        return False, None, None
    x = Fraction(f*b-(e-1)*c,D)
    y = Fraction(c*d-(a-1)*f,D)
    initial = x,y
    bad = set(primefactors(delta))
    for g in w:
        bad.update(primefactors(x.denominator))
        bad.update(primefactors(y.denominator))
        assert (x,y)!=(0,0)
        bad.update(primefactors(gcd(x.numerator,y.numerator)))
        x,y = y,g+(x+y)/g
    assert (x,y)==initial
    return D*delta<0, initial, sorted(bad)


def allowed(w, m, x, y):
    for g in reversed(w):
        x,y = (g*y-g*g-x)%m,x
        if gcd(x,y,m)!=gcd(g,m):
            return
    return x,y


def cycle(w, p, budget=None):
    m = p
    while any(g%m==0 for g in w):
        m *= p
    ended = set()
    for i in range(m*m):
        if budget is not None and i>budget:
            raise OverflowError(f'local graph for {w} at {p}')
        a = divmod(i,m)
        if a in ended:
            continue
        seen = {}
        while a is not None and a not in seen and a not in ended:
            seen[a] = len(seen)
            a = allowed(w,m,*a)
        if a is not None and a in seen:
            return m,a,len(seen)-seen[a]
        ended.update(seen)
    return None


def test(w,budget=None):
    expanding,center,primes = data(w)
    if not expanding:
        raise ValueError('test is for expanding words')
    cycles = {}
    for p in primes:
        c = cycle(w,p,budget)
        if c is None:
            return False,p
        cycles[p] = c
    return True,cycles


def brute(w,n,R):
    best = None
    for a in range(1,R+1):
        for b in range(1,R+1):
            if best and best <= (max(a,b),a,b):continue
            x,y = a,b
            for i in range(n*len(w)):
                g = w[i%len(w)]
                if gcd(x,y)!=g:break
                x,y = y,g+(x+y)//g
            else:best = max(a,b),a,b
    return best


if __name__=='__main__':
    for seq in sys.argv[1:] or ['1,3,2','2,1,1','2,2,1,1','2,2,2,1,1']:
        w = tuple(map(int,seq.split(',')))
        if min(w)<1 or max(w)<=1: raise ValueError
        print(w, data(w), test(w),flush=True)
