"""Exact comparisons for two insufficient intermediate assertions."""
from math import factorial as fac, comb, prod
from itertools import permutations
from collections import Counter
from functools import cache
from fractions import Fraction as Q
import json


def distribution(k,n,b):
    ps=[tuple(int(j==p[i])for i in range(k)for j in range(k))for p in permutations(range(k))]
    @cache
    def predecessors(t):
        return [r for p in ps if min(r:=tuple(map(int.__sub__,t,p)))>=0]
    @cache
    def f(t):
        return sum(f(r) for r in predecessors(t)) if any(t) else 1
    def ratio(a,j):
        return Q(f(a)*fac(j)**(k*k-2*k)*prod(fac(v)for v in a),
                 prod(fac(j-v)for v in a))
    at=Counter({b:1})
    result=[]
    powers=[]
    for m in (n,n-1,n-2):
        s=Counter()
        nxt=Counter()
        for z,count in at.items():
            s[ratio(z,m)]+=count*f(z)
            for t in predecessors(z):
                nxt[t]+=count
        assert sum(s.values())==f(b)
        at=nxt
        result.append({str(r):a for r,a in sorted(s.items())})
        powers.append(prod(r**a for r,a in s.items()))
    assert powers[0]*powers[2]<powers[1]**2
    return dict(order=k,n=n,counts=f(b),values=result,convex=False)


def row_mass(n,m,b,a):
    return Q(comb(n,m))**(len(b)-2)*prod(
        Q(comb(w,u),comb(n-w,m-u))for w,u in zip(b,a))


def doubling():
    a=row_mass(7,3,(1,3,3),(0,3,0))
    b=row_mass(7,3,(1,3,3),(1,2,0))
    c=row_mass(14,6,(2,6,6),(1,5,0))
    assert a==b==Q(7,16) and c==Q(13,64)
    ratio=2*(a*b/c)**12
    assert ratio==2*Q(49,52)**12 and ratio<1
    return dict(order=12,n=7,m=3,ratio=str(ratio))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    d=distribution(4,3,tuple(int(i!=j)for i in range(4)for j in range(4)))
    e=distribution(3,8,tuple(6 if i==j else 1 for i in range(3) for j in range(3)))
    print(json.dumps(dict(convexity=[d,e],dilation=doubling()),indent=2))
