"""Independent checks of the finite part of the order-four argument.

No imports from the main proof scripts. Requires Python >=3.10 with asserts.
Uses exact factorial ratios, sorted rows, and sums of permutation matrices.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, combinations_with_replacement
from math import comb, factorial, prod
import json


if not __debug__:
    raise RuntimeError('enable assertions')

U=10**16

@cache
def log_interval(v):
    # Reduce the mantissa to [1,2], then bound -log(1-z) by a
    # positive series with ratio at most one half.
    assert v>0
    if v==1:
        return 0,0
    if v==2:
        k=0
    else:
        k=v.bit_length()-1
    z=1-Q(2**k,v)
    assert 0<=z<=Q(1,2)
    t=z
    a=0
    for j in range(1,70):
        a+=(U*t)//j
        t*=z
    assert U*t/(70*(1-z)) < 1
    b=a+70
    if k:
        c,d=log_interval(2)
        return a+k*c,b+k*d
    return a,b


def upper_log(x):
    return log_interval(x.numerator)[1]-log_interval(x.denominator)[0]


def lower_log(x):
    return -upper_log(1/Q(x))


def rowset(n):
    for u in range(n//4+1):
        for v in range(u,(n-u)//3+1):
            for w in range(v,(n-u-v)//2+1):
                last=n-u-v-w
                if last<n:
                    yield (u,v,w,last)


def poisson_scores(m):
    def log_mass(j):
        if j==0:
            return 0,0
        x=Q(j**j,factorial(j))
        return lower_log(x)-j*U,upper_log(x)-j*U
    d=log_mass(m)[0]
    scores=[]
    for row in rowset(m):
        z=sum((m*m+3*(m-i)**2)*(log_mass(m-i)[1]-d)for i in row)
        assert 7*(z+d*m*m)<-U*m*m
        scores.append(z+d*m*m)
    return len(scores)


def scores(n,m):
    p=Q(m,n)
    def mass(r,i):
        return comb(r,i)*p**i*(1-p)**(r-i)
    g=mass(n,m)
    s=[]
    for b in range(n):
        d=n-b
        j,l=divmod(d*m,n)
        z=(n-l)*upper_log(mass(d,j)/g)
        if l:
            z+=l*upper_log(mass(d,j+1)/g)
        s.append(z * (n*n+3*d*d))
    base=upper_log(g)*n**3
    return [(base+sum(s[i] for i in row),row) for row in rowset(n)]


I=list(permutations(range(4)))
P=[tuple(int(t[i]==j) for i in range(4) for j in range(4)) for t in I]


@cache
def representatives(s):
    # Every integral s-regular bipartite multigraph is a sum of s matchings.
    options={tuple(map(sum,zip(*p))) for p in combinations_with_replacement(P,s)}
    todo=set(options)
    result=[]
    while todo:
        a=min(todo)
        o={tuple(a[4*i+j] for i in p for j in q)for p in I for q in I}
        assert o <= todo
        todo.difference_update(o)
        result.append(a)
    return len(options),tuple(result)


@cache
def all_factors(m):
    return list({tuple(map(sum,zip(*p))) for p in combinations_with_replacement(P,m)})


def weight(b,n):
    return Q(prod(factorial(n-i)for i in b),
             prod(factorial(i)for i in b)*factorial(n)**8)


def verify(n,m,d):
    cnt,reps=representatives(n//d)
    vals=[]
    for c in reps:
        b=tuple(d*i for i in c)
        z=Q(0)
        for f in all_factors(m):
            if all(x<=y for x,y in zip(f,b)):
                h=tuple(map(int.__sub__,b,f))
                z+=weight(f,m)*weight(h,n-m)
        z/=weight(b,n)
        assert z>=1 and (z==1)==all(t in (0,n)for t in b)
        if z>1:
            vals.append(z)
    return dict(n=n,m=m,divisor=d,matrices=cnt,classes=len(reps),
                min_strict=str(min(vals)))


def main():
    seen=0
    cases=[]
    for m in range(1,12):
        for n in range(2*m,8*m):
            table=scores(n,m)
            seen+=len(table)
            a=max(table)[0]
            if a<0:
                continue
            d=2 if n==2*m else 3
            assert n%d==0
            extreme=max(x for x,r in table if any(i%d for i in r))
            assert extreme+a<0
            cases.append(verify(n,m,d))
    assert len(cases)==6
    print(json.dumps(dict(totals=dict(
        poisson_rows=sum(map(poisson_scores,range(2,12))),
        finite_rows=seen,exceptional_parameters=len(cases),
        matrices=sum(it['matrices'] for it in cases),
        classes=sum(it['classes'] for it in cases)),cases=cases),indent=2))


if __name__=='__main__':
    main()
