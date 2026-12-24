"""Finite tests for Note 11, including a rational enclosure of the example.
Python >= 3.10. No numerical optimization or nonstandard packages required.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from random import Random
import json

if not __debug__:
    raise SystemExit("Run without -O.")


def valuation(x, p):
    assert x > 0
    a = 0
    while x % p == 0:
        a += 1
        x //= p
    return a


def cumulative(d, p, n):
    poly = {0: 1}
    c = Counter(valuation(i,p) for i in d)
    for _ in range(n):
        z = Counter()
        for i,a in c.items():
            for j,b in poly.items():
                z[i+j] += a*b
        poly = z
    out = []
    t = 0
    for i in range(max(poly)+1):
        t += poly[i]
        out.append(t)
    assert t == len(d)**n
    return out


def cost(s, n, t, m, primes=(2,3,5)):
    # The examples use no primes beyond this list.
    assert gcd(*s)==1 and n >= 1 and m >= 1
    for x in list(s)+list(t):
        for p in primes:
            x //= p**valuation(x,p)
        assert x==1
    worst, at = Q(len(t)**m, len(s)**n), ('rank',0)
    for p in primes:
        a,b = cumulative(s,p,n), cumulative(t,p,m)
        for j in range(max(len(a),len(b))):
            ratio = Q(b[min(j,len(b)-1)],a[min(j,len(a)-1)])
            if ratio>worst:
                worst,at = ratio,(p,j)
    return -(-worst.numerator//worst.denominator), at


def direct_smith(d):
    # Elementary 2-by-2 diagonal replacement with gcd and lcm.
    d = list(d)
    for i in range(len(d)):
        for k in range(i+1,len(d)):
            if d[k] % d[i]:
                g = gcd(d[i],d[k])
                d[i],d[k] = g,d[i]*d[k]//g
    assert all(y%x==0 for x,y in zip(d,d[1:]))
    return d


def direct_cost(s, n, t, m):
    a = direct_smith(prod(w) for w in product(s,repeat=n))
    b = direct_smith(prod(w) for w in product(t,repeat=m))
    for h in range(1,len(b)+1):
        if h*len(a)>=len(b) and all(y%a[i//h]==0 for i,y in enumerate(b)):
            return h
    raise AssertionError


def log_bounds(x, terms=30):
    # log(x) = 2*atanh((x-1)/(x+1)). Bound the tail by a geometric series.
    assert 1<=x<=3
    w = (x-1)/(x+1)
    low = 2*sum(w**(2*i+1)/(2*i+1) for i in range(terms))
    return low,low+2*w**(2*terms+1)/((2*terms+1)*(1-w*w))


def min_log_ratio():
    # The derivative numerator is strictly increasing by the proof in Note 11.
    lo,hi = Q(3959175599744,10**13),Q(3959175599745,10**13)
    signs = []
    for x in (lo,hi):
        a,b = 2+x*x,2+x
        u,v = log_bounds(a)
        y,z = log_bounds(b)
        signs.append((2*x*b*y-a*v,2*x*b*z-a*u))
    assert signs[0][1]<0<signs[1][0]
    l = log_bounds(2+lo*lo)[0] / log_bounds(2+hi)[1]
    r = log_bounds(2+hi*hi)[1] / log_bounds(2+lo)[0]
    assert Q(879643463620,10**12)<l<r<Q(879643463621,10**12)
    return dict(x=["0.3959175599744","0.3959175599745"],
                rate=["0.879643463620","0.879643463621"], exact_rational_checks=True)


def main():
    rng = Random(424180)
    trials = 1000
    for _ in range(trials):
        d = (1,2,3,4,5,6,8,9,10,12,15,18,20,24,25,30,45)
        while True:
            s = rng.choices(d,k=rng.randint(2,4))
            if gcd(*s)==1:
                break
        t = rng.choices(d,k=rng.randint(1,4))
        n,m = rng.randint(1,3),rng.randint(1,3)
        assert cost(s,n,t,m)[0]==direct_cost(s,n,t,m)
    s,t = (1,4,4),(1,4)+(8,)*8
    assert cost(s,9,t,2)[0]==1 and cost(s,8,t,2)[0]>1
    # Explicit diagonal maps for the 9-to-2 witness. Each target coordinate
    # uses one distinct input coordinate, times an integer multiplier.
    a = sorted((prod(w),i) for i,w in enumerate(product(s,repeat=9)))
    b = sorted((prod(w),i) for i,w in enumerate(product(t,repeat=2)))
    assignments = {}
    for (x,i),(y,j) in zip(a,b):
        assert y%x==0 and j not in assignments
        assignments[j] = (i,y//x)
    assert len(assignments)==len({v[0] for v in assignments.values()})==100
    records = []
    for n in range(1,160):
        m = 2*n//9
        if m>=1:
            assert cost(s,n,t,m)[0]==1
        c,at = cost(s,n,t,m+1)
        assert c>1
        if n in (5,8,9,27,54,108,159):
            records.append(dict(n=n,m=m,first_forbidden_cost=c,threshold=at))
    a,b = (1,1,4),(1,1,2)
    data = []
    for n in (1,5,10,25,50,100,250,500):
        m = 0
        for j in range(n,0,-1):
            if cost(a,n,b,j)[0]==1:
                m = j
                break
        c,at = cost(a,n,b,n)
        data.append(dict(n=n,best_m=m,equal_length_cost=c,threshold=at))
    print(json.dumps(dict(random_smith_checks=trials,rate_enclosure=min_log_ratio(),
                         two_unit_factors=data,one_unit_factor=records,
                         nine_to_two=assignments),indent=2))


if __name__=='__main__':
    main()
