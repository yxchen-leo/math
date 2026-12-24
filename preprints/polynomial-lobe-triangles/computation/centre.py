"""Exact checks that accompany local.cpp, global.cpp and Proof.md.
Run with python3 centre.py. Uses only the standard library.
"""
from fractions import Fraction as Q
from math import factorial, nextafter, inf

def check(b):
    if not b:
        raise ArithmeticError("verification failed")

# Alternating sums. All arguments are nonnegative and at most 2.
# k=-1 evaluates exp(-t); k=0,2 evaluates J_k(t).
def bounds(t, k=-1):
    check(0 <= t <= 2)
    N=72
    m=t.numerator
    q=t.denominator
    s=Q(0)
    u=Q(1)
    for i in range(N+1):
        term=u if k==-1 else 2*u/((2*i+k+1)*(2*i+k+3))
        s+=term
        u=u*Q(-m,q*(i+1))
    return s-term,s

def contact(d,x):
    z=x*x
    A=1+z+2*d*z*(1-z)
    L,U=bounds(d*z)
    return A*L-1,A*U-1

def locate(d):
    mid=Q(".68265369669767538623686534624512647")
    l=mid-Q("1e-33")
    r=mid+Q("1e-33")
    check(contact(d,l)[0]>0 and contact(d,r)[1]<0)
    for _ in range(18):
        x=(l+r)/2
        y,z=contact(d,x)
        if y>0:
            l=x
        elif z<0:
            r=x
        else:
            raise ArithmeticError("unresolved sign")
    return l,r

def stationary(d,l,r):
    L=(1-r*r)*bounds(d*r*r)[0]
    U=(1-l*l)*bounds(d*l*l)[1]
    a,b=bounds(d,0)
    p,q=bounds(d,2)
    return p*(1-U)-r*r*U*b,q*(1-L)-l*l*L*a

d0=Q("1.8802149351978898185943815421326964")
d1=Q("1.8802149351978898185943815421326965")
x0=locate(d0)
x1=locate(d1)
check(stationary(d0,*x0)[0]>0)
check(stationary(d1,*x1)[1]<0)
l=x1[0]
r=x0[1]
check(Q(".68")<l<r<Q(".69"))
# The contact equation decreases with d on this x interval.
L=(1-r*r)*bounds(d1*r*r)[0]
U=(1-l*l)*bounds(d0*l*l)[1]
low=l/(2*(1-L)*bounds(d0,0)[1])
high=r/(2*(1-U)*bounds(d1,0)[0])
R=Q(".895530951209085040898990814777983")
check(R < low < high < R+Q("1e-33"))
A0=Q(".4166511195624903")
A1=Q(".4166511195624905")
T0=Q("1.63843000689522")
T1=Q("1.63843000689524")
check(A0**2*(2+2*d1)<1<A1**2*(2+2*d0))
check(T0<l/A1 and r/A0<T1)
print("PASS centre: 0.895530951209085040898990814777983 < rho < 0.895530951209085040898990814777984")

# Bounds excluding low heights and bounding the penalty.
def low_exp(x):
    return sum(x**k/factorial(k) for k in range(16))
check(low_exp(Q("1.65"))>Q(150,29))
check(3*Q(".58")*Q("1.65")/(4*(1-Q(".58")/3))<Q(".89"))
t=Q("1.45")
check((1+t)/low_exp(t)<min(Q(".58"),1-t*t/5))

# Independent rational checks of the constants used by the C++ intervals.
def enclose(v):
    return Q(nextafter(v,-inf)),Q(nextafter(v,inf))

def straddle(v,fun,increasing=True):
    l,h=enclose(v)
    if not increasing:
        l,h=h,l
    check(fun(l)<0<fun(h))

straddle(.90617984593866399280, lambda x: 63*x**4-70*x*x+15)
straddle(.53846931010568309104, lambda x: 63*x**4-70*x*x+15,False)
straddle(.23692688505618908751, lambda x: (900*x-322)**2-13**2*70,False)
straddle(.47862867049936646804, lambda x: (900*x-322)**2-13**2*70)
straddle(128./225, lambda x:225*x-128)
a,b=enclose(.69314718055994530942)
s=2*sum(Q(1,3**(2*j+1)*(2*j+1)) for j in range(30))
check(a<s<s+Q(1,3**60)<b)
check(Q(3,factorial(20))<Q("2e-18"))
check(Q(1,37)/(1-Q(".112"))<Q(".04"))
check(Q(".112")**18*Q(".04")<Q("1e-18"))
check(enclose(.8955309512089)[1]<R)
print("PASS elementary inequalities and quadrature constants")
