"""Rational verification for the two bounds on binomial second derivatives.

This file needs only Python >=3.10. No floating-point values are used.
The binomial law has m=n+1 trials. W is the positive variation of
g_j=(j-np) Bin(n,p){j}; the protected version charges 3/4 at j=1.
"""
from math import comb, factorial, isqrt
from fractions import Fraction as Q
from collections import Counter
import json


def split(v):
    """Exact Bernstein controls after subdivision at 1/2, scaled by 2^m."""
    k=len(v)-1
    left=[]
    right=[]
    row=list(v)
    while row:
        left.append(row[0]<<k)
        right.append(row[-1]<<k)
        k-=1
        row=[x+y for x,y in zip(row,row[1:])]
    return left,right[::-1]


def small(n):
    m=n+1
    # For j=0..n, m*g_j has just two nonzero Bernstein controls.
    # Include identically zero polynomials at -1 and n+1.
    rows=[[0]*(m+1)]
    for j in range(n+1):
        v=[0]*(m+1)
        v[j]=j*(m-j)
        v[j+1]=-(j+1)*(m-j-1)
        rows.append(v)
    rows.append([0]*(m+1))
    # Only need 0<=p<=1/2.
    stack=[([split(row)[0] for row in rows],1)]
    leaves=0
    deepest=0
    max_std=max_prot=Q(0)
    while stack:
        A,depth=stack.pop()
        assert depth<=20
        scale=m<<(depth*m)
        r=s=0
        for u in zip(*A):
            pos=sum(max(0,b-a) for a,b in zip(u,u[1:]))
            r=max(r,pos)
            s=max(s,4*pos-max(0,u[2]-u[1]))
        if 10000*r<5518*scale and 1000*s<4*513*scale:
            leaves+=1
            deepest=max(deepest,depth)
            max_std=max(max_std,Q(r,scale))
            max_prot=max(max_prot,Q(s,4*scale))
        else:
            for sides in zip(*(split(v) for v in A)):
                stack.append((sides,depth+1))
    return leaves,deepest,max_std,max_prot


def exp_low(x,t=36):
    assert x>=0
    return sum(x**k/factorial(k) for k in range(t+1))


def sqrt_bounds(d,scale=10**12):
    z=isqrt(d.numerator*scale*scale//d.denominator)
    return Q(z,scale),Q(z+1,scale)


def constants():
    # 3.1415 < pi via Machin's identity and the alternating series.
    low=16*sum(Q((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(6))-Q(4,239)
    assert low>Q(31415,10000)
    pi=Q(31415,10000)
    e=exp_low(Q(1))
    upper=e+Q(38,37*factorial(37))
    assert Q(5518,10000)*2*upper<3
    assert (1-Q(25,1024))*2*pi*e*Q(245,1000)**2>1
    assert Q(513,1000)*Q(1946,1000)<1 and exp_low(Q(1946,1000))>7
    assert 4**4<7**3
    # Upper bound on -g_i for 1<=i<=10 by Poisson comparison.
    for i in range(1,11):
        lo,hi=sqrt_bounds(Q(1+4*i))
        u,v=(lo+1)/2,(hi+1)/2
        bound=v*(i+v)**i/factorial(i)/exp_low(i+u,64)
        top={1:3091,2:2931,3:2849}.get(i,2797)
        assert bound<Q(top,10000),i
    # For i>=11, y=1/t <= 13/50.
    y=Q(13,50)
    assert 11*y*y+y>1
    assert (1-y)*2*pi*exp_low(1+y/3+y*y/6)*Q(2679,10000)**2>1
    # Upper maxima at n=64. Check each index, no monotonicity in j assumed.
    n=64
    for j in range(1,20):
        lo,hi=sqrt_bounds(1+4*j*(1-Q(j,n)))
        r=(2*j+1-hi)/(2*(n+1))
        s=(2*j+1-lo)/(2*(n+1))
        assert 0<r<s<Q(j,n)<Q(1,2)
        bound=(j-n*r)*comb(n,j)*s**j*(1-r)**(n-j)
        for limit,top in [(3,1965),(4,2034),(5,2082),(7,2148),(9,2192),(19,2312)]:
            if j<=limit:assert bound<Q(top,10000),(j,limit)
    # The special transition i=1, j=5.
    assert Q(81,20)/exp_low(3-Q(1,128))<Q(2033,10000)
    assert 6/exp_low(Q(3))<Q(299,1000)
    # Case i=0 in the protected estimate.
    for end,base,cap1,cap2 in [(Q(7,5),1,368,142),(Q(8,5),Q(7,5),346,200),(Q(2),Q(8,5),324,280)]:
        assert Q(base)/exp_low(Q(base))<Q(cap1,1000)
        assert end*(end-1)/exp_low(end*Q(63,64))<Q(cap2,1000)
        assert Q(3*cap1+cap2,4000)+Q(1965,10000)<Q(513,1000)
    # Positive polynomial needed to bound g3-g0. Exact positive coefficients
    # after t=(left+right*x)/(1+x) on four adjacent intervals.
    poly=[Q(11,20*factorial(j)) for j in range(8)]
    poly[1]-=1
    poly[3]-=Q(5,9)
    poly[4]+=Q(5,27)
    lower=[]
    for a in range(4):
        L,U=Q(a,2),Q(a+1,2)
        B=[sum(poly[j]*comb(j,i)*L**(j-i)*(U-L)**i for j in range(i,8))
           for i in range(8)]
        coeff=[sum(B[i]*Q(comb(j,i),comb(7,i)) for i in range(j+1)) for j in range(8)]
        assert min(coeff)>0
        lower.append(str(min(coeff)))
    return lower


def run():
    data=constants()
    stats=Counter()
    a=b=Q(0)
    for n in range(1,64):
        leaves,depth,x,y=small(n)
        stats['degrees']+=1
        stats['leaves']+=leaves
        stats['max_depth']=max(stats['max_depth'],depth)
        a=max(a,x)
        b=max(b,y)
    return dict(small=dict(stats,unweighted_control=str(a),protected_control=str(b)),
                polynomial_minima=data)


if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    print(json.dumps(run(),indent=2))
