"""Symbolic check of the posterior-pair formula and a rigorous finite test.

All logs of positive rationals are linear combinations of log primes.
A constant term is stored at index 1. No numerical evaluation of logarithms.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json


@lru_cache(maxsize=64000)
def factors(n):
    assert n>0
    d=2
    out=[]
    while d*d<=n:
        j=0
        while n%d==0:
            n//=d
            j+=1
        if j:
            out.append((d,j))
        d+=1 if d==2 else 2
    if n>1:
        out.append((n,1))
    return tuple(out)


def add_log(expr, x, a):
    for p,k in factors(x.numerator):
        expr[p]+=a*k
    for p,k in factors(x.denominator):
        expr[p]-=a*k


def test(w,p):
    q=1-p
    u=p*q
    n=len(w)
    pairs=list(combinations(range(n),2))
    # Subset masses and derivatives by product rule.
    cells={}
    for a in range(1<<n):
        x=[(a>>j)&1 for j in range(n)]
        val=sum(t*v for t,v in zip(w,x))
        P0=1
        P1=P2=0
        for t in x:
            r=p if t else q
            s=1 if t else -1
            P2,P1,P0=r*P2+2*s*P1, r*P1+s*P0, r*P0
        P=P0
        c=cells.setdefault(val,[0,0,0,[0]*n,[0]*len(pairs)])
        c[0]+=P
        c[1]+=P1
        c[2]+=P2
        for i,t in enumerate(x):
            if t:
                c[3][i]+=P
        for k,(i,j) in enumerate(pairs):
            if x[i] and x[j]:
                c[4][k]+=P
    assert sum(c[0] for c in cells.values())==1
    left,right=Counter(),Counter()
    V=0
    for P,P1,P2,single,both in cells.values():
        left[1]+=u*u*P1**2/P
        add_log(left,P,P2*u*u)
        h=[z/P for z in single]
        V+=P*sum((z-p)**2 for z in h)
        for k,(i,j) in enumerate(pairs):
            a,b,r=h[i],h[j],both[k]/P
            for x,y,coeff in [(r,a*b,q*q),(a-r,a*(1-b),-u),
                              (b-r,(1-a)*b,-u),(1-a-b+r,(1-a)*(1-b),p*p)]:
                assert 0<=x<=1 and 0<=y<=1
                right[1]+=2*P*coeff*(y-x)
                if x:
                    assert y>0
                    add_log(right,x/y,2*P*coeff*x)
    right[1]+=V
    assert V>=u and left==right, (w,p,left,right)
    return len(cells)


def run(limit):
    cases=0
    outputs=0
    for m in range(1,limit+1):
        for w in combinations_with_replacement(range(-2,3),m):
            if not any(w): continue
            for p in [F(1,2),F(1,3),F(3,4),F(1,16)]:
                outputs+=test(w,p)
                cases+=1
    return dict(max_bits=limit,checks=cases,total_nonempty_cells=outputs,
                weights=[-2,-1,0,1,2],parameters=['1/2','1/3','3/4','1/16'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max',type=int,default=5,choices=range(1,8))
    if not __debug__: raise SystemExit('Run without -O')
    print(json.dumps(run(parser.parse_args().max),indent=2))
