"""Exact rational checks for the uniform unit disk, density positive at zero."""
from fractions import Fraction as F
import math
from decimal import Decimal, localcontext

if not __debug__:
    raise SystemExit("Run without -O.")

def enclosure(t,k=24):
    """Return intervals for M(t), t M'(t)-M(t), for t>0."""
    assert t>0 and k>=2
    x=t*t/4
    a=F(1)
    s=a
    d=-a
    for j in range(1,k+1):
        a*=x/(j*(j+1))
        s+=a
        d+=(2*j-1)*a
    # Ratio of each series from term k onwards is <= this decreasing bound.
    q=x*(2*k+1)/((k+1)*(k+2)*(2*k-1))
    assert 0<q<1
    return (s,s+a*q/(1-q)), (d,d+(2*k-1)*a*q/(1-q))

def nice(y):
    with localcontext() as ctx:
        ctx.prec=20
        return str(Decimal(y.numerator)/Decimal(y.denominator))

def bracket():
    ta,tb=F("2.17247615287905"),F("2.17247615287906")
    assert enclosure(ta)[1][1]<0<enclosure(tb)[1][0]
    assert F("2.17247615")<ta<tb<F("2.17247616")
    assert F("1.26447869")<ta/enclosure(tb)[0][1]
    assert tb/enclosure(ta)[0][0]<F("1.26447870")
    t1,t2=F(21,10),F(9,4)
    assert enclosure(t1)[1][1]<0<enclosure(t2)[1][0]
    for _ in range(55):
        t=(t1+t2)/2
        lo,hi=enclosure(t)[1]
        if hi<0:t1=t
        elif lo>0:t2=t
        else: raise ValueError("increase truncation")
    assert enclosure(t1)[1][1]<0<enclosure(t2)[1][0]
    s1=enclosure(t1)[0][0]
    s2=enclosure(t2)[0][1]
    c1,c2=t1/s2,t2/s1
    def interval_out(name,a,b):
        q=10**14
        i=math.floor(a*q)
        j=math.ceil(b*q)
        assert F(i,q)<a<b<F(j,q)
        print(f"{name}: {nice(F(i,q))} < value < {nice(F(j,q))}")
    interval_out("theta",t1,t2)
    interval_out("M(theta)",s1,s2)
    interval_out("C",c1,c2)
    assert F("2.17247")<t1<t2<F("2.17249")
    assert F("1.26447")<c1<c2<F("1.26449")

if __name__=="__main__":
    x=F(9,8)
    assert x/2+x**2/4+(5*x**3/144)/(1-F(1,10))==F(3825,4096)
    bracket()
    print("PASS: rational series bounds. No stochastic hypothesis is tested.")