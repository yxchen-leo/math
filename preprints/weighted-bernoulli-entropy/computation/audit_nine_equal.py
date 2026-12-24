"""Rational verification for the theorem on nine representations of equal size.
This is distinct from the unrestricted nine-coordinate calculation.
Run with python -B and assertions enabled.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from audit_kernel import loglo
from audit_small_eleven import laws
from audit_eleven import LOG, UNIT
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

def low(m):
    c=Q(19 if m==3 else 15,100)
    todo=['0'];leaves=[]
    while todo:
        bits=todo.pop()
        assert len(bits)<=12
        h=Q(int(bits,2)+1,2**len(bits))
        beta=(1-2*h)**2/(4*h*(1-h))
        D=max((d-beta*d*(d-2))/m for d in range(2,m+1,2))
        J=[min(Q(2*(r*r//4),r),(r-1)*D) for r in range(1,10)]
        X,Y,scale=laws(m,bits)
        def atom(x,y):
            return max((Q(LOG[r]+int(y>0 and r>1),UNIT)-c*(r-1))*y+c*J[r-1]*x
                       for r in range(1,10))
        top=max(sum(atom(x,y) for x,y in zip(u,v)) for u,v in zip(X,Y))/scale
        if top<Q(1999,2000):
            leaves.append((bits,top))
        else:todo.extend([bits+'0',bits+'1'])
    return dict(m=m,leaves=len(leaves),max_depth=max(len(b) for b,v in leaves),
                upper=str(max(v for b,v in leaves)))

def constants():
    c,A,C=Q(47,400),Q(1258,1000),Q(523,1000)
    for r in range(1,10):
        left=Q(LOG[r],UNIT);right=left+Q(int(r>1),UNIT)
        assert left<=loglo(Q(r))<=-loglo(Q(1,r))<=right
        assert 0<=left-c*(r-1)<=right-c*(r-1)<=A
        assert 2*c*(r*r//4)/r<=(C/A)*(left-c*(r-1))
    assert sum(Q(1,factorial(j)) for j in range(12))*Q(1104,1000)>3
    assert Q(552,1000)*A+8*c*(Q(1,4)+Q(1,16)+Q(1,256))<Q(992,1000)
    # Bound the fixed-set second derivative and the interpolation error.
    assert Q(1415,1000)**2>2 and Q(245,100)**2>6 and Q(49,10)**2>24
    assert Q(193,100)**2<16*Q(15,64)
    assert (Q(1415,1000)*(C+A/8)+A/2*Q(245,193)+A*Q(49,10))*Q(32,15)<18
    assert Q(18*25,16*8*64**2)<Q(1,1000)
    # Large dimensions. pi > 3.14159 by the alternating arctangent series.
    pi=Q(314159,100000)
    assert 16*sum(Q((-1)**i,(2*i+1)*5**(2*i+1)) for i in range(8))-Q(4,239)>pi
    n=512
    assert 4*(1+Q(1,n))<=Q(401,100)
    assert A*(1+Q(1,n*n)-Q(6,5)**2)+C<=0
    assert Q(221,100)>=1+Q(6,5)+Q(1,n)
    assert Q(36,50)+Q(6,5)==Q(192,100)
    assert Q(192,100)+Q(221,100)**2/(2*(1-Q(221,100)**2/n))<Q(9,2)
    assert (3*A+C+A/(n*n))**2<2*pi*Q(1717,1000)**2
    assert Q(401,100*n)<Q(1,10)**2
    assert Q(1717,1000)*Q(401,100)*Q(5,2)/24<Q(72,100)
    y=1+C/A
    v=Q(118985,100000)
    assert v*v>y
    # In the integral and the boundary term only even powers of v occur
    # after factoring out the exact square root sqrt(y).
    J=sum((-y/2)**i/(factorial(i)*(2*i+1)) for i in range(13))
    E=sum((-y/2)**i/factorial(i) for i in range(13))
    assert J>0 and E>0
    assert (2*v*(C*J+A*E))**2<2*pi*Q(9891,10000)**2
    assert (Q(9891,10000)+A/n**2+Q(72,100*n))/(1-Q(9,2*n))<Q(1999,2000)

def grid():
    peak=0;loc=None;num=0
    for m in range(16,512):
        s=isqrt(m);d=64*s
        choose=[comb(m,k) for k in range(m+1)]
        for i in range(33):
            a=32*s-i;b=d-a
            C=1781*m*a*b
            total=0
            for k,t in enumerate(choose):
                x=d*k-m*a
                y=C-1258*x*(x+a-b)
                if y>0:total+=t*a**k*b**(m-k)*y
            den=1000*m*a*b*d**m
            value=(total*UNIT+den-1)//den
            if value>peak:peak=value;loc=[m,i]
            num+=1
    assert num==16368 and peak<=992593
    return dict(grid_points=num,upper_millionths=peak,first_peak_index=loc)

if __name__=='__main__':
    constants()
    print(json.dumps(dict(low=[low(m) for m in range(2,16)],**grid()),indent=2))
