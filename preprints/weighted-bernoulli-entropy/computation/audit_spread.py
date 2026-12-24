"""Uniform binomial controls and constants for the cardinality spread bound.

Python >= 3.10, no external packages. All checks use integers or rationals.
"""
import json
from math import isqrt,comb,factorial
from fractions import Fraction as Q
from audit_kernel import loglo


def upper_sqrt(x):
    scale=10**9
    assert x>=0 and isinstance(x,Q)
    y=Q(1+isqrt(x.numerator*scale**2//x.denominator),scale)
    assert y*y>x
    return y


# (R, dimension threshold, D times 100, divisor of m, W times 10^4)
cases=[(4,8,73,8,5130),(4,24,54,6,5130),(4,45,49,5,4900),
       (5,10,88,10,4946),(5,11,88,11,5000),
       (5,36,66,9,4900),(5,96,62,8,4900),
       (6,18,110,18,4910),(6,64,85,15,4900),
       (7,45,140,45,4900),(7,96,110,41,4900)]


def constants():
    rows=[]
    for r,n,t,d,A in cases:
        D=Q(t,100)
        v=(1+D/n)/d
        assert 0<v<Q(1,2)
        gamma2=D/(1+D/n) if n==10 else D
        w=1+2*upper_sqrt(gamma2*D)/n
        h=1+2*upper_sqrt(v*(1-v))
        bound=v*(w+upper_sqrt(w*w+4*gamma2*h))/2
        margin=1-bound+Q(A,10000)*loglo(Q(1,r))
        assert margin>Q(1,2500)
        rows.append(dict(R=r,n=n,D=str(D),divisor=d,cap=str(Q(A,10000)),
                         residual_millionths=(10**6*margin).__floor__()))
    return rows


def gaussian():
    # All m >= 512 with mB <= 1.4.
    m=512
    h=Q(7,5)
    z=Q(101,100)
    assert z*z>1+h/m**2
    assert h<Q(119,100)**2
    assert z+Q(119,100)+Q(119,100)/m<Q(221,100)
    assert z*Q(119,100)+z*z*h/2<2
    x=Q(221,100)**2
    assert x/(2*(1-x/m))+2<Q(9,2)
    assert 4*(1+h/m)<Q(402,100)
    pi=Q(31415,10000)
    assert (3+h/m**2)**2<2*pi*Q(121,100)**2
    assert Q(402,100*m)<Q(1,100)
    assert Q(121,100)*Q(212,100)*Q(402,100)/24<Q(43,100)
    assert 2/(sum(Q(1,factorial(i)) for i in range(10))*pi)<Q(484,1000)**2
    assert (Q(484,1000)+h/m**2+Q(43,100*m))/(1-Q(9,2*m))<Q(490,1000)


def grid(m,denom,count):
    s=isqrt(m)
    d=denom*s
    u=(Q(1,4)-Q(count,d)**2)
    # Uniform interpolation of every fixed partial sum, W=max of these.
    r=upper_sqrt(2*Q(1)) * Q(2,m)+Q(4*count,d)*upper_sqrt(6/(m*u))+upper_sqrt(Q(24))
    err=r/(2*u)*Q(m,8*d*d)
    best=0
    scale=1
    denpow=d**m
    idx=0
    for i in range(count+1):
        a=d//2-i
        b=d-a
        assert 4*m*a*b<=m*d*d
        # Positive support satisfies |dk-ma| <= sqrt(m) d.
        h=isqrt(m*d*d)+1
        assert h*(h-abs(b-a))>m*a*b
        l=max(0,(m*a-h)//d)
        k2=min(m,(m*a+h)//d+1)
        z=comb(m,l)*a**l*b**(m-l)
        y=0
        for k in range(l,k2+1):
            x=k*d-m*a
            y+=z*max(0,m*a*b-x*(x+a-b))
            if k<k2:
                z,w=divmod(z*(m-k)*a,b*(k+1))
                assert w==0
        den=m*a*b*denpow
        if y*scale>best*den:
            best=y
            scale=den
            idx=i
    return best,scale,err,idx


def run():
    gaussian()
    rows=constants()
    intervals=[]
    for lo,hi,denom,count,cap,D in [
            (10,10,256,128,4946,88),(11,17,64,32,5000,88),
            (18,31,64,40,4910,140),(32,511,64,40,4900,140)]:
        peak=0
        for m in range(lo,hi+1):
            d=denom*isqrt(m)
            assert Q(count,d)**2>=Q(D,4*(100*m+D))
            num,den,err,i=grid(m,denom,count)
            bound=Q(num,den)+err
            assert bound<Q(cap,10000),(m,i,bound)
            if bound>peak:peak=bound;where=[m,i]
        intervals.append(dict(first=lo,last=hi,nodes=(hi-lo+1)*(count+1),peak=where,
                cap=str(Q(cap,10000)),upper_millionths=-((-peak*10**6).__floor__())))
    return dict(parameters=rows,intervals=intervals)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Do not disable assertions.")
    print(json.dumps(run(),ensure_ascii=False,indent=2))
