"""Exact supplementary checks for unequal cardinalities at T=mB<=1."""
from fractions import Fraction as Q
from math import isqrt
import json
from audit_eleven import (LOG, UNIT, P, positive, translate, deriv, tail, at, gauss,
                          up)

diam=Q(126,1000)
var=Q(257,256**2)
rem=Q(53,100)
growth=Q(1135,1000)
lower=Q(88,100)
penalty=Q(34,10)
eps=Q(1,1000)
poly=[Q(P[i//2],10000) if i%2==0 else Q(0) for i in range(11)]


def parameters(r):
    # z0, a, b
    return ((Q(115,100),Q(26,100),Q(76,1000)) if r<=8
            else (Q(19,10),Q(23,100),Q(67,1000)))


def verify_tail(r):
    L,a,b=parameters(r)
    H=Q(LOG[r],UNIT)-rem*var
    C=Q(isqrt(10**12*(r*r//4))+1,UNIT)*Q(122,1000)
    assert b<a*(L*L-1-eps)
    s=list(poly)
    s[0]-=b+(1+eps)*a
    s[2]+=a
    count=tail([-x for x in s],L)
    # Slack is an increasing quadratic on the ray z>=L.
    g=H-a*(r-1)
    t=2+a*r*growth
    assert g>0 and 2*g*L>t*var
    slack=g*(L*L-1-eps)+b*(r-1)-C-(1+t*(L+diam))*var
    assert slack>0,(r,slack)
    return count,(slack*UNIT).__floor__()


def correction():
    # Variables x>=0, y=gamma in [0,1]. Use signed argument s*x.
    leaf=0
    v=deriv(poly)+[Q(0)]
    w=deriv(v)+[Q(0)]
    for r in (2,8,9,11):
        bound=parameters(r)[0]+diam
        pivot=1-diam
        for s in (-1,1):
            for ratio in (lower,growth):
                l=Q(r,4)*ratio
                for side,(a,b) in enumerate(((Q(0),pivot),(pivot,bound))):
                    # penalty - (1 - 2*y*(s*x-diam/2)
                    #  + rem*y^2*((x+diam)^2-1)_+
                    #  + ratio*r/4*(P''(s*x)-2*y*P'(s*x)+y^2*P(s*x)))
                    C=[-l*t for t in w]
                    D=[2*l*s*t for t in v]
                    E=[-l*t for t in poly]
                    C[0]+=penalty-1
                    D[0]-=diam
                    D[1]+=2*s
                    if side:
                        E[0]+=rem*(1-diam**2)
                        E[1]-=2*rem*diam
                        E[2]-=rem
                    # Degree-two Bernstein coefficients on each y-interval.
                    for k in range(4):
                        h,j=Q(k,4),Q(k+1,4)
                        for y,z in [(h,h),(h,j),(j,j)]:
                            f=[c+d*(y+z)/2+e*y*z for c,d,e in zip(C,D,E)]
                            leaf+=positive(f,a,b)
    return leaf


def grid():
    mx=0
    for m in range(512,1024):
        k=isqrt(m)
        for i in range(49):
            value=at(m,64,48*k-i,96*k)
            if value>mx:mx=value;arg=(m,i)
    assert mx+2600<986100
    return dict(nodes=512*49,millionths=mx,first_peak=arg)


def local():
    assert 4*var<diam**2 and var<Q(4,1000)
    assert 1+Q(1,256**2)<1+eps
    assert Q(1,2)+diam/(6*(1-diam/4))<rem
    assert 1+diam+rem*diam**2<growth and lower*growth<1
    tail_checks=[verify_tail(r) for r in range(2,12)]
    return dict(derivative_tests=correction(),
        tail_intervals=sum(v for v,s in tail_checks),
        tail_slack_millionths=min(s for v,s in tail_checks))


def run():
    L=local()
    bound=Q(9861,10000)
    x=Q(gauss(),UNIT)
    upper=(x+Q(173,100*1024))/(1-Q(45,10*1024))
    assert upper<bound
    assert Q(979746+2600,UNIT)<bound
    total=bound+penalty*var
    assert total<Q(9995,10000)
    return dict(local=L,gaussian_millionths=up(upper*UNIT),
                total_millionths=up(total*UNIT),grid=grid())


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions.')
    print(json.dumps(run(),indent=2))
