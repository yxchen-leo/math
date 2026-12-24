"""Rational enclosures for the ordinary and strict limits.

No floating point or third-party modules.  See paper, section on evaluation.
Run with ordinary assertions enabled, e.g. python -B constants.py.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt

TERMS, R, DIGITS = 160, 120, 60
SCALE = 10**104

def floor_grid(q):
    return (q.numerator*SCALE)//q.denominator

def ceil_grid(q):
    return -floor_grid(-q)

def rounded(a,b):
    return (Q(floor_grid(a),SCALE),Q(ceil_grid(b),SCALE))

def atan_inverse(n):
    # Consecutive alternating partial sums.
    assert TERMS % 2 == 0 and n>1
    lower=sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(TERMS))
    return rounded(lower,lower+Q(1,(2*TERMS+1)*n**(2*TERMS+1)))

def twice_atanh(x):
    assert 0<=x<1
    y=x*x
    # Rational outward rounding at each positive term.
    lo=hi=0
    a=b=x
    for i in range(TERMS):
        lo+=floor_grid(2*a/(2*i+1))
        hi+=ceil_grid(2*b/(2*i+1))
        a,b=rounded(a*y,b*y)
    return Q(lo,SCALE),Q(hi,SCALE)+2*b/((2*TERMS+1)*(1-y))

def elementary():
    a,b=atan_inverse(5)
    c,d=atan_inverse(239)
    p,q=rounded(16*a-4*d,16*b-4*c)
    assert 3<p<q<4
    l,u=twice_atanh(Q(1,3))
    # log pi = 2 log 2 - 2 atanh((4-pi)/(4+pi)).
    v=twice_atanh((4-p)/(4+p))[1]
    w=twice_atanh((4-q)/(4+q))[0]
    x,y=rounded(2*l-v,2*u-w)
    s=isqrt(2*SCALE**2)
    return (p,q),(l,u),(x,y),(Q(s,SCALE),Q(s+1,SCALE))

def bernoulli(m):
    b=[Q(1)]
    for n in range(1,2*m+1):
        b.append(-sum(comb(n+1,i)*b[i] for i in range(n))/(n+1))
    assert b[1]==Q(-1,2) and b[2]==Q(1,6) and b[4]==-Q(1,30)
    return b

def zetas(p,q):
    b=bernoulli(R)
    table=[None]
    for r in range(1,R+1):
        c=abs(b[2*r])/(2*factorial(2*r))
        a,d=rounded(c*(2*p)**(2*r),c*(2*q)**(2*r))
        assert a<=d and d>1
        table.append((max(Q(1),a),d))
    return table

def enclose():
    (p,q),(l,u),(a,b),(h,j)=elementary()
    z=zetas(p,q)
    lo,hi=rounded(4*a/q**2,4*b/p**2)
    for r in range(1,R+1):
        left=right=Q(0)
        for t in range(r):
            den=4**t*(r-t)
            left+=z[t+1][0]/den
            right+=z[t+1][1]/den
        lo,hi=rounded(lo+2*left*(z[r][0]-1)/q**2,hi+2*right*(z[r][1]-1)/p**2)
    hi+=Q(4,9*4**R)
    assert lo>2*u/p
    strict=rounded((lo-2*u/p)/j,(hi-2*l/q)/h)
    return (lo,hi),strict

def show(name,bounds):
    a,b=bounds
    assert 0<a<=b<1
    assert b-a<Q(1,10**70)
    c=(a*10**DIGITS).__floor__()
    assert Q(c,10**DIGITS)<a and b<Q(c+1,10**DIGITS)
    print(f"0.{c:0{DIGITS}d} < {name} < 0.{c+1:0{DIGITS}d}")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    d,shift=enclose()
    print(f"Exact rational bounds, R={R}, {DIGITS} decimal places.")
    show("d",d)
    show("d_strict",shift)
