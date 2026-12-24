"""Exact checks for the nonsmall dimensions of the eleven-representation bound.

All computations use Python 3.10+ integers and rationals. Run without -O.
"""
from fractions import Fraction as Q
from math import comb,isqrt,factorial
from functools import lru_cache
import json

from audit_kernel import loglo
from pair_moments import P,y,paired,direct,nonnegative

UNIT=10**6
LOG=[0,0,693147,1098612,1386294,1609437,1791759,1945910,2079441,
     2197224,2302585,2397895]


def up(x):
    return -((-x).__floor__())


def controls(v,a,b):
    """Bernstein coefficients on [a,b] of sum v_i z^i."""
    degree=len(v)-1
    x=[sum(v[j]*comb(j,k)*a**(j-k) for j in range(k,degree+1))*(b-a)**k
       for k in range(degree+1)]
    return [sum(Q(comb(i,j),comb(degree,j))*x[j] for j in range(i+1))
            for i in range(degree+1)]


def deriv(v):return [i*c for i,c in enumerate(v)][1:]


def positive(v,a,b,depth=0):
    if min(controls(v,a,b))>=0:return 1
    assert depth<13,(v,a,b)
    w=(a+b)/2
    return positive(v,a,w,depth+1)+positive(v,w,b,depth+1)


def tail(v,a):
    # Verify v<=0 on the ray, using the reciprocal variable.
    return positive([-c for c in reversed(v)],Q(0),1/a)


@lru_cache(None)
def params(n):
    assert n in (24,64)
    return (124,Q(17,10)) if n==24 else (122,Q(9,8))


@lru_cache(None)
def table(n):
    g,_=params(n)
    data=[]
    for r in range(2,12):
        X=(UNIT*g)**2*(r*r//4)
        ceil=(isqrt(X)+999)//1000
        if (1000*ceil)**2<X:ceil+=1
        assert (1000*(ceil-1))**2<X<=(1000*ceil)**2
        x=(LOG[r]+1)*(n*n+1)+n*n*ceil
        z=LOG[r]*n*n
        w=(r-1)*100*n*n
        data.append((x,z,w))
    return data


def polys(n):
    for x,z,w in table(n):
        v=[Q(0)]*11
        for j,u in enumerate(P):v[2*j]=Q(-u*w,UNIT*n*n)
        v[0]+=Q(x,UNIT*n*n)
        v[2]-=Q(z,UNIT*n*n)
        yield v


def translate(v,c):
    x=list(v)
    x[0]+=c
    return x


def check_polys(n):
    _,L=params(n)
    leaves=0
    for q in polys(n):
        v=deriv(q)
        w=deriv(v)
        leaves+=positive(translate([-t for t in q],Q(231,100)),Q(0),L)
        for side in (-1,1):
            leaves+=positive(translate([side*t for t in v],Q(31,10)),Q(0),L)
        leaves+=positive(translate(w,9),Q(0),L)
        leaves+=tail(q,L)
        if n==64:
            # Gaussian density times q has second derivative at least -4.4.
            c=list(w)+[Q(0)]*4
            for i,x in enumerate(v):c[i+1]-=2*x
            for i,x in enumerate(q):
                c[i]-=x
                c[i+2]+=x
            leaves+=positive(translate(c,11),Q(0),L)
    return leaves


def numerator(n,Y,D):
    """UNIT * n^2 * D^5 * F(sqrt(Y/D))."""
    d2=D*D; d3=d2*D; d4=d2*d2; d5=d4*D
    a,b,c,d,e,f=P
    V=((((f*Y+e*D)*Y+d*d2)*Y+c*d3)*Y+b*d4)*Y+a*d5
    X=Y*d4
    return max(0,max(x*d5-z*X-w*V for x,z,w in table(n)))


def gauss():
    # The trapezoid inequality for a function with curvature >=-4.4.
    n=64
    N=144
    h=Q(9,8*N)
    pi=Q(31415,10000)
    u=Q(39895,100000)
    assert 2*pi*u*u>1 and u<Q(2,5)
    S=0
    for i in range(N+1):
        x=i*h
        t=Q(numerator(n,x.numerator**2,x.denominator**2),
            UNIT*n*n*x.denominator**10)
        f=sum((-x*x/2)**j/factorial(j) for j in range(13))
        S+=u*t*f*(1 if i==0 or i==N else 2)
    S=S*h+Q(44,10)*N*h**3/6
    assert S<Q(981,1000)
    m=512
    assert Q(9,8)+Q(1,m)+1<Q(221,100)
    assert Q(9,8)+Q(9,8)**2/2<Q(192,100)
    assert Q(221,100)**2/(2*(1-Q(221,100)**2/m))+Q(192,100)<Q(9,2)
    assert 4*(1+Q(1,m))<Q(401,100)
    assert Q(44,10)*Q(235,100)*Q(401,100)/24<Q(173,100)
    assert (Q(981,1000)+Q(173,100*m))/(1-Q(9,2*m))<Q(994,1000)
    return up(S*UNIT)


def outer():
    # mB >= 1; use a quadratic correction.
    c=Q(16,100)
    A=Q(100,100)
    for r in range(2,12):
        assert Q(LOG[r],UNIT)<loglo(Q(r))
        assert Q(LOG[r]+1,UNIT)>-loglo(Q(1,r))
        assert 0<Q(LOG[r],UNIT)-c*(r-1)<Q(LOG[r]+1,UNIT)-c*(r-1)<A
    n=24
    D=Q(1,4)+Q(1,n)+Q(1,n*n)
    assert Q(513,1000)*A+10*c*D<Q(99,100)
    assert Q(552,1000)*A+10*c*Q(2,n)<Q(99,100)
    # If mp < 2 then B > 1/2, so d - B d(d-2) <= 2.
    assert (1-Q(4,n))**2/(4*Q(2,n))>Q(1,2)


def interpolation():
    # On [3/8,1/2], |1-2p|<=1/4 and u>=15/64.
    u=Q(15,64)
    L=Q(17,10)
    b=Q(1,8)/u
    a=Q(207,100)
    v=Q(489,100)
    assert a*a*u>1 and v*v<24
    assert a+b*L/v<Q(227,100)
    assert 2*b*a+(3*b*b+1/u)*L/v<Q(41,10)
    assert (L+a/8/v)*a<Q(365,100)
    assert (1+(a/8/v)**2)/u<Q(43,10)
    s=(Q(43,10)*Q(231,100)+2*Q(365,100)*Q(227,100)*Q(31,10)
       +9*Q(227,100)**2+Q(41,10)*Q(31,10)/v)
    assert s<120
    assert Q(120*25,16*8*96**2)<Q(26,10000)


def at(m,n,a,d):
    b=d-a
    _,L=params(n)
    D=4*m*a*b
    width=isqrt((L*L*D).__floor__())+1
    center=2*m*a+b-a
    lo=max(0,(center-width)//(2*d))
    hi=min(m,(center+width)//(2*d)+1)
    z=comb(m,lo)*a**lo*b**(m-lo)
    S=0
    for k in range(lo,hi+1):
        S+=z*numerator(n,(2*d*k-center)**2,D)
        if k<hi:
            z,r=divmod(z*(m-k)*a,b*(k+1))
            assert r==0
    return up(Q(S,n*n*D**5*d**m)) # millionths


def mid():
    out=[]
    for n,last in ((24,63),(64,511)):
        peak=0
        for m in range(n,last+1):
            k=isqrt(m)
            for i in range(49):
                f=at(m,n,48*k-i,96*k)
                if f>peak:peak=f;arg=[m,i]
        assert peak<991400
        out.append(dict(first=n,last=last,nodes=49*(last-n+1),
                        millionths=peak,first_peak=arg))
    return out


def run():
    outer()
    interpolation()
    pairs=[]
    f=paired()
    for n in [24,64]:
        gamma,_=params(n)
        ok,depth,count=nonnegative(10*gamma*y-f,(1,1,Q(1,n)))
        assert ok
        pairs.append(dict(n=n,depth=depth,boxes=count,other_leaves=check_polys(n)))
    return dict(moment_checks=direct(),polynomial_boxes=pairs,
                gaussian_millionths=gauss(),grid=mid())


if __name__=="__main__":
    if not __debug__:raise RuntimeError('Do not disable assertions.')
    print(json.dumps(run(),indent=2))
