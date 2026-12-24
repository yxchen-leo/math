"""Rational checks for the row-wise collision kernel and its tail estimates.

Run with Python 3.10 or newer. No optimizer or floating point evaluations.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import json
from audit_kernel import loglo

# lambda * 1000, epsilon * 100000, varentropy * 100, (m0,D)
rows={
 9:(258,55,193,[(24,8),(32,7),(64,6)]),
 10:(237,80,206,[(32,11),(64,8),(128,7),(256,Q(13,2))]),
 11:(220,110,219,[(48,13),(64,11),(96,10),(256,9)]),
 12:(204,100,231,[(64,18),(96,15),(128,14),(256,13)]),
 13:(191,106,242,[(128,23),(256,20),(512,19)]),
 14:(180,114,253,[(256,40),(512,34),(1024,32)]),
 15:(170,115,263,[(1024,112),(2048,101),(4096,97)])
}


def up(x):return -((-x).__floor__())


def bounds(r):
    a,b,c,_=rows[r]
    return Q(a,1000),Q(b,100000),Q(c,100)


def varentropy(r):
    n=r-1
    _,_,v=bounds(r)
    # Take t just above (1+1/sqrt(1+v))/2 and below the maximizer.
    t=Q(1,2)+Q(isqrt((10**14/(1+v)).__floor__())+1,2*10**7)
    assert Q(1,2)<t<1
    assert 1/(2*t-1)**2-1<v
    assert -(2*t-1)*loglo((1-t)/(n*t))<2
    return int(2*10**7*t)


@lru_cache(None)
def loghi(x):return -loglo(1/x)


@lru_cache(None)
def values(n,w):
    return loglo(1+n*w)/n, w*loglo(1+n/w)/n


def kernel(r):
    n=r-1
    lam,eps,_=bounds(r)
    gap=Q(1)
    # Lower chords for both candidates. Tangents for log w and w/(1+w).
    def visit(a,b,k=0):
        nonlocal gap
        c=(a+b)/2
        h=loghi(c)
        g=min(v-max(lam*(1+(h+(w-c)/c)/2)-eps*(1+w),
                    Q(35,100)*(c/(1+c)+(w-c)/(1+c)**2))
              for w in (a,b) for v in values(n,w))
        if g>=0:
            gap=min(gap,g)
            return 1,k
        assert k<22,(r,a,b,g)
        l,d=visit(a,c,k+1)
        m,e=visit(c,b,k+1)
        return l+m,max(d,e)
    u=Q(256)
    count,depth=visit(Q(1),u)
    # On [256, infinity) the left sides increase, while the logarithmic
    # test decreases. The other right side is less than .35.
    assert lam/(2*u)<eps and min(values(n,u))>Q(35,100)
    return dict(intervals=count,max_depth=depth,slack_times_1e9=(gap*10**9).__floor__())


def entropy(r,z):
    lam,eps,_=bounds(r)
    x=lam*(1-z)
    assert 0<x<1
    return x-1-loglo(x)+2*(r-1)*eps*(1-z)


def outer(r,m,D):
    _,_,v=bounds(r)
    V=v*Q(825,1000)
    D=Q(D)
    assert 0<D<=Q(m,2)
    z=Q(1,4)/D+Q(1,m)+D/(m*m)
    a=(1+Q(1,2*m))*entropy(r,z)+V*(1+D/m)*(1+D/(3*m))/D
    # v_m is rounded upwards. For m>=24 it exceeds sqrt(3), so
    # B -> B/[(1+B)(1+B/3)] is decreasing there.
    b=1+Q(isqrt(2*(m-1)*10**12)+1,4*10**6)
    assert b*b>3
    g=min(Q(2*m,7),m*b/((1+b)*(1+b/3)))
    t=(1+b/m)*entropy(r,Q(2,m))+V/g
    assert max(a,t)<Q(9999,10000),(r,m,D,float(a),float(t))
    return dict(n=m,D=str(D),low_B=up(a*10**6),high_B=up(t*10**6))


def bridge():
    # T>=1 for r<=11 and m>=256*Delta^2, B<=1/2.
    m=256
    z=Q(1,4)+Q(1,m)+Q(1,m*m)
    s=(1+Q(1,2*m))*entropy(11,z)+Q(3,2*m)
    assert s<Q(996,1000)
    return up(s*10**6)


def run():
    return dict(rows=[
        dict(r=r,t_times_2e7=varentropy(r),kernel=kernel(r),
             outer=[outer(r,n,d) for n,d in rows[r][-1]]) for r in rows],
        bridge_millionths=bridge())


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions.')
    print(json.dumps(run(),indent=2))
