"""Explicit constants for the two independent linear sieves and their product.
The assertions only compare integers or rationals. The displays use floats.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
if not (here/'certify.py').is_file():
    sys.path.insert(0, str(here.parent))
from certify import gamma_certificate

def dickman_hi(mesh=10000, end=30, scale=10**76):
    # rho(v) = v^(-1) integral_[v-1,v] rho, v>1.
    # Convexity gives the trapezoidal upper rule, including the unknown
    # final half-node. Round upwards after moving it to the left.
    table = [scale]*(mesh+1)
    interior = (mesh-1)*scale
    for i in range(mesh+1, end*mesh+1):
        num = 2*interior + table[i-mesh]
        den = 2*i-1
        table.append((num+den-1)//den)
        interior += table[i] - table[i-mesh+1]
    assert all(0 < y <= x <= scale for x,y in zip(table, table[1:]))
    def upper(v):
        idx = Q(v)*mesh
        assert idx.denominator == 1 and 0 <= idx <= end*mesh
        return Q(table[idx.numerator],scale)
    return upper

def triangular(rho, S, start, step):
    assert start > 1 and step > 0
    n = (S-2*start)/step
    assert n.denominator == 1 and n >= 1
    n = n.numerator
    gammaLo, gammaHi = Q(5614,10000), Q(5615,10000)
    points = [start+j*step for j in range(n+1)]
    d = [rho(w-1)/(gammaLo*w) for w in points]
    u = 1+2*d[0]
    err = (2*u+d[0])*d[-1] + sum((d[j]+d[j-1])*d[n-j] for j in range(1,n+1))
    return err, u, n

def constants(rho, t, a, b, S, start=Q(4), step=Q(1,4)):
    # P=sum_(d<=X^a) mu(d)b_{floor X^b}(j/d), b=0 means log.
    t,a,b,S = map(Q,(t,a,b,S))
    assert 1/t < a
    assert S/t < a and a+b+S/t < Q(1,2)
    assert start > 2
    gammaHi = Q(5615,10000)
    err,u,n = triangular(rho,S,start,step)
    worst = gammaHi**2 * a**2 * t**4 * (2*u*u*err + err*err)
    print('t',t,'a',a,'b',b,'S', S, 'N', n, 'U0',float(u),
          'one', float(err), 'final',float(worst))
    return worst, err

def precise_euler():
    # 1/(2(N+1)) < H_N - log N - gamma < 1/(2N).
    # Integrate (j+1-x)/(x*(j+1)) on each [j,j+1], then sum j>=N.
    from math import factorial
    n,scale = 10000,10**40
    low = Q(sum(scale//i for i in range(1,n+1)),scale)
    high = low+Q(n,scale)
    def ex(x):
        return sum(x**i/factorial(i) for i in range(66))
    assert high < 10
    l,h = Q(56145948,10**8), Q(56145949,10**8)
    rem = Q(10**66,factorial(66))/(1-Q(10,67))
    assert l < n/(ex(high-Q(1,2*(n+1)))+rem) <= n/ex(low-Q(1,2*n)) < h
    return l,h

def simplexes(t=Q(21,2), m=20000, scale=10**35):
    # B_k(t) = integral from k to t of B_{k-1}(u-1)/(u-1).
    # Left numerator and right denominator for the lower bound, reversed above.
    assert (t*m).denominator == 1
    end = int(t*m)
    def run(upper):
        a=[scale]*(end+1)
        out=[Q(1)]
        for k in range(2,int(t)+1):
            b=[0]*(end+1)
            for i in range(k*m+1,end+1):
                j=i-m
                if upper:
                    b[i]=b[i-1]+(a[j]+j-2)//(j-1)
                else:
                    b[i]=b[i-1]+a[j-1]//j
            a=b
            out.append(Q(a[-1],scale))
        return out
    return run(False),run(True)

def six(rho):
    gl,gh=precise_euler()
    t=Q(21,2)
    kL,kH=gl*t,gh*t
    S,start,step=Q(1048,100),Q(124,100),Q(1,2)
    sP=Q(599,100)
    assert S<t and sP/t<Q(4,7)
    E,_,n=triangular(rho,S,start,step)
    assert n==16
    rr=2*kH*kH*E
    cr=4*t*rho(sP-1)/sP
    print('t=21/2: E, RR, two cross terms, sum',*[float(x) for x in (E,rr,cr,rr+cr)])
    print('baseline',float((kL-1)**2),float((kH-1)**2))
    B,C=simplexes()
    tail,low=sum(C[6:]), sum(B[6:])
    odd_lo = sum(B[1:6:2])-sum(C[2:6:2])
    odd_hi = sum(C[1:6:2])-sum(B[2:6:2])
    print('alternating 2..6 term',float(odd_lo),float(odd_hi))
    assert Q(99,100)<odd_lo<=odd_hi<Q(101,100)
    total_err=2*t*rho(Q(949,100)-1)/Q(949,100)
    print('tails k>=7',float(low),float(tail))
    e=Q(1199,100000)
    predlo=(kL-1-total_err-tail)**2
    predhi=(kH-1+total_err-low)**2
    print('k=2..6 prediction',float(predlo),float(predhi))
    print('sufficient >',float((kH-1)**2+rr+cr-e))
    assert E < Q(2611,10**8)
    assert rr < Q(18148,10**7) and cr < Q(25571,10**7)
    assert rr+cr < Q(4372,10**6)
    assert Q(23964202,10**6)<(kL-1)**2<(kH-1)**2<Q(23964204,10**6)
    assert Q(23960194,10**6)<predlo<predhi<Q(23960198,10**6)
    assert Q(23964204+4372-11990,10**6) < Q(239566,10**4)
    assert Q(239566,10**4) < Q(999851,10**6)*predlo
    assert Q(23964204+4372-11990,10**6)<Q(99985,10**5)*predlo
    failTail=32*sum((i+1)*C[i] for i in range(6,10))
    print('upper bound on both high factor tails',float(failTail))
    assert failTail < Q(92,1000)
    assert Q(23964202-4372-11990-92000,10**6)>Q(23855,1000)
    assert Q(23964204+4372-1000000,10**6)<23
    assert Q(23964202-4372-1000000-92000,10**6)>Q(22867,1000)
    return E,rr,cr,predlo,predhi

def check():
    gamma_certificate()
    rho=dickman_hi()
    x,y=constants(rho,12000,Q(249,1000),Q(249,1000),Q(95,4))
    assert x<Q(2,10**9) and y<Q(1955,10**27)
    x,y=constants(rho,64,Q(1,4),0,Q(63,4))
    assert x<Q(378,10**8) and y<Q(524,10**14)
    six(rho)

if __name__ == '__main__':
    check()
