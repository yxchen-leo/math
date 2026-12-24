"""Degree-thirteen calculation in the accompanying paper, over the rational numbers.

Classes x, h, t, c, a are indexed in this order. In the code p denotes
a. Compute with power sums and independently with the factored total
class. No geometry or smoothness assertions are inferred by this script.
Python 3.10 or later. No third-party requirements.
"""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache as cache
class Poly(dict):
 def __add__(a,b):
    if not isinstance(b,dict):b=unit(b)
    r=Poly(a)
    for k,v in b.items():
        r[k]=r.get(k,0)+v
        if not r[k]:del r[k]
    return r
 __radd__=__add__
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return (-a)+b
 def __neg__(a):return a*(-1)
 def __mul__(a,b):
    if not isinstance(b,dict):return Poly({k:v*b for k,v in a.items() if v*b})
    r=Poly()
    for k,u in a.items():
        for l,v in b.items():
            z,f=mult(k,l)
            if f:r[z]=r.get(z,0)+f*u*v
    return r
 __rmul__=__mul__
 def __pow__(a,n):
    if n==0:return unit()
    if n==1:return a
    w=a**(n//2)
    return w*w*(a if n%2 else 1)
 def __truediv__(a,n):return a*Q(1,n)
@cache(None)
def mult(k,l):
 x,h,t,c,p=[a+b for a,b in zip(k,l)]
 f=1
 if c>=2:t+=1;c-=2;p+=1;f=-2
 if x>5 or h>6 or t>2 or p>1 or t+c+p>3 or (c and (p or t>=2)) or x+h+t+c+p>10:f=0
 return (x,h,t,c,p),f
def unit(a=1):return Poly({(0,)*5:Q(a)})
x,h,t,c,p=[Poly({tuple(int(j==i)for j in range(5)):Q(1)})for i in range(5)]
def theta(a,b):return a*a*t+a*b*c+2*b*b*p
def top(n,e):
 # D degree n. E degree n+1. A=K+2*(1-e)p+4D, B=(1-e)p+3D.
 # h=h_e relative to E-e p, first Chern of tautological dual h-x+(e-1/2)p
 z=4*h+(4*e-2)*p
 part=[(1,3+4*n-2*e,4,2-2*e,z+(2-2*e)*p),
       (-1,3*n-e,3,1-e,z-x+(1-e)*p),
       (1,1,0,0,z-4*x)]
 m=n+4-e
 assert m==sum(i*j for i,j,*_ in part)
 ps=[None]
 cc=[unit()]
 for k in range(1,m+1):
    ps.append(sum(sig*(r*u**k-k*theta(a,b)*u**(k-1))for sig,r,a,b,u in part))
    cc.append(sum((-1)**(j-1)*ps[j]*cc[k-j]for j in range(1,k+1))/k)
 return cc[-1]
@cache(None)
def push(n,e,i,j):
 a=i-(n-2);b=j-(n-1-e)
 if a<0 or b<0:return Poly()
 return t**a*theta(1,Q(1,2)-e)**b/(factorial(a)*factorial(b))
def integrate(g,n,e):
 z=Poly()
 for (i,j,a,b,v),w in g.items():
    z+=push(n,e,i,j)*t**a*c**b*p**v*w
 return 2*z.get((0,0,2,0,1),0)
def direct(e):
    # Distribute the exponential factors. The base has dimension three.
    D=8-e
    U=4*h+2*e*p
    V=4*h-x+(3*e-1)*p
    W=4*h-4*x+(4*e-2)*p
    A=-theta(4,2-2*e);B=theta(3,1-e)
    from math import comb
    r=Poly()
    for i in range(4):
        for j in range(4-i):
            f=A**i*B**j/(factorial(i)*factorial(j))
            for k in range(2):
                for b in range(D-i-j-k+1):
                    a=D-i-j-k-b
                    # (1+U)^(19-2e-i) (1+V)^(-12+e-j) (1+W)
                    const=comb(19-2*e-i,a)*comb(11-e+j+b,b)*(-1)**b
                    r+=const*f*(W**k)*(U**a)*(V**b)
    return r

def verify(e):
    a=top(4,e)
    b=direct(e)
    if any((a-b).values()):raise ArithmeticError("two expansions disagree")
    c=integrate(a,4,e)/2
    print(e, 'coefficient', c, 'per theta characteristic', 32*c)
    return 32*c

if __name__=='__main__':
    full,sub=verify(0),verify(1)
    maps=full-3*sub
    if (full,sub,maps)!=(1966080,286720,1105920):raise ArithmeticError("count")
    print('degree 13 per theta characteristic',maps)
    print('degree 13 for the fixed curve',16*maps)
