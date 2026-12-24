"""A narrow interval supporting Cantor many counterexamples to MO 390971.
Use integer dyadic enclosures, a certified small-angle rotation and a balanced
product tree. The output bounds the signed Chambers discriminant at E=-2.
Requires Python 3.10+ and assertions. No floating point trigonometry.
"""
from fractions import Fraction as Q
from math import factorial,gcd
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
PREC=192
S=1<<PREC
ZERO=(0,0)
ONE=(S,S)
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def times(x,y):
    a,b=x;c,d=y
    p=a*c,b*c,a*d,b*d
    return min(p)>>PREC,-((-max(p))>>PREC)
def enclose(a,b):
    assert a<=b
    return int(a*S//1),-int((-b*S)//1)

def arctan_inv(n):
    terms=52
    v=sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(terms))
    return v,v+Q(1,(2*terms+1)*n**(2*terms+1))

def rotation(q):
    a,b=arctan_inv(5)
    c,d=arctan_inv(239)
    # Machin's formula. First round pi outwards, to keep later powers small.
    l,u=enclose(16*a-4*d,16*b-4*c)
    x,y=Q(2*l,q*S),Q(2*u,q*S)
    assert 0<x<=y<Q(1,1000)
    def poly(v,r):
        return sum((-1)**k*v**(2*k+r)/factorial(2*k+r) for k in range(10))
    cos=enclose(poly(y,0),poly(x,0)+x**20/factorial(20))
    sin=enclose(poly(x,1),poly(y,1)+y**21/factorial(21))
    return cos,sin

def matmul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (plus(times(a,e),times(b,g)),plus(times(a,f),times(b,h)),
            plus(times(c,e),times(d,g)),plus(times(c,f),times(d,h)))

def proof(q):
    u,v=rotation(q)
    x,y=ONE,ZERO
    width=0
    def product(n):
        nonlocal x,y,width
        if n==1:
            z=(-2*(S+x[1]),-2*(S+x[0]))
            x,y=plus(times(x,u),neg(times(y,v))),plus(times(x,v),times(y,u))
            width=max(width,x[1]-x[0],y[1]-y[0])
            return (z,neg(ONE),ONE,ZERO)
        a=product(n//2)
        b=product(n-n//2)
        return matmul(b,a)
    a,_,_,d=product(q)
    assert x[0]<=S<=x[1] and y[0]<=0<=y[1] and width<1<<(PREC-132)
    l,r=plus(plus(a,d),plus(ONE,ONE))
    assert l<=r
    if r<0:
        sign=-1
        l,r=-r,-l
    else:
        sign=1
    assert l>4*S
    return dict(denominator=q,sign=sign,lower_power_of_two=l.bit_length()-1-PREC,
                upper_power_of_two=r.bit_length()-PREC,
                relative_error_bits=l.bit_length()-(r-l).bit_length()-1,
                rotation_width_units=width)

if __name__=="__main__":
    q=100000
    l,r=proof(q+2),proof(q)
    assert q>8 and q%2==0 and l['sign']!=r['sign']
    print(json.dumps(dict(prec=PREC,left=l,right=r,
           width=str(Q(1,q)-Q(1,q+2))),indent=2))
