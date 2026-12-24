"""Recheck Theorem T's grouped counting and a finite negative local term.

Uses exact rational intervals. The entropy second derivative is an average.
This is a single output, not a counterexample to concavity.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from fiber_model import Fiber, brute

scale = 10**28


def down(x):
    return Q((x*scale).__floor__(),scale)


def up(x):
    return Q((x*scale).__ceil__(),scale)


def normalized_log(x):
    """Enclose log x on [1,2] by the positive series for twice atanh."""
    assert 1 <= x <= 2
    r=(x-1)/(x+1)
    t=r
    lo=Q(0)
    for k in range(32):
        lo+=2*t/(2*k+1)
        t*=r*r
    return down(lo),up(lo+2*t/(65*(1-r*r)))


two=normalized_log(Q(2))


@lru_cache(None)
def logQ(t):
    assert t>0
    j=t.numerator.bit_length()-t.denominator.bit_length()
    v=t/(Q(2)**j)
    if v<1:
        v*=2
        j-=1
    a,b=normalized_log(v)
    return a+min(j*two[0],j*two[1]), b+max(j*two[0],j*two[1])


def phi(x,y):
    assert x>=0 and y>=0
    if x==0:return y,y
    a,b=logQ(x/y)
    return max(Q(),down(x*a-x+y)),up(x*b-x+y)


def add(x,y,r=Q(1)):
    return x[0]+min(r*y[0],r*y[1]),x[1]+max(r*y[0],r*y[1])


def decimal(z):
    a,b=z
    assert a<=b
    return [(a*10**12).__floor__(),(b*10**12).__ceil__()]


def local(model):
    p=Q(model.L+1,model.m)
    q=1-p
    A,B=model.sizes()
    b=Q(B,A+B)
    margins,pairs=model.table(b)
    V=sum(j*(x-p)**2 for x,j in margins.items())
    P=D=Z=(Q(0),Q(0))
    for (x,y,z),count in pairs.items():
        P=add(P,phi(z,x*y),count)
        D=add(D,phi(x-z,x*(1-y)),count)
        Z=add(Z,phi(1-x-y+z,(1-x)*(1-y)),count)
    K=add(add(add((V,V),P,q*q),Z,p*p),D,-2*p*q)
    ratio=tuple(x/V for x in K)
    event=(A+B)*p**(model.L+1)*q**(model.m-model.L-1)
    assert 0 < event < 1
    return dict(inputs=model.__dict__,p=str(p),A=A,B=B,b=str(b),V=str(V),
                pair_classes=len(pairs),scaled_intervals={
                    'P':decimal(P),'D':decimal(D),'Z':decimal(Z),
                    'local K':decimal(K),'K/V':decimal(ratio),'log Pr(Y=y)':decimal(logQ(event))})


def run():
    small=[(2,2,1,2,0,1,2,1,12),(3,2,2,1,1,3,2,2,17),(2,3,1,3,0,2,3,2,16)]
    small=[brute(Fiber(*row)) for row in small]
    record=local(Fiber(3,28,2,15,0,17,1,1,104))
    assert record['b']=='208658/900713'
    a,b=record['scaled_intervals']['K/V']
    assert -92*10**9 < a <= b < -91*10**9
    return dict(brute_force=small,denominator=10**12,local_example=record)


if __name__=='__main__':
    if not __debug__:raise SystemExit("Do not disable assertions.")
    print(json.dumps(run(),indent=2))
