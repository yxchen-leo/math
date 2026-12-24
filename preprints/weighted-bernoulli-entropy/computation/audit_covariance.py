"""Auxiliary exact checks for Theorem R. No floating-point arithmetic or SVD.
The proof works for every size without a computer calculation.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import isqrt
import json
from audit_asymmetric import log_bounds
if not __debug__:raise RuntimeError("Enable assertions")

def const():
    l=F("0.903696948")
    h=F("0.903696950")
    assert log_bounds(1+l)[1]<2*l/(1+2*l)
    assert log_bounds(1+h)[0]>2*h/(1+2*h)
    B=F("0.48184604")
    assert 8*h/(1+l)/(1+2*l)**2<B
    assert 8*l/(1+h)/(1+2*h)**2>F("0.48184602")
    c=F("1.275549")
    assert B*c**3<1
    for a,y in product(map(F,range(1,5)),map(F,range(1,6))):
        t=y*y+2*y+a
        n=2*y*(y+a)
        assert (1+y)*((4*y+2*a)*t-n*(2*y+2))-t*t==-y**4-2*a*y**3+2*a*a*y+a*a
    for rho in (l,h,F(9,10),F(2,3)):
        a=(1-rho)/2
        assert 2*rho*(rho+a)/(rho**2+2*rho+a)==2*rho/(1+2*rho)
        v=2*rho/(1+2*rho)
        assert (1+rho)*v*v/(rho*((1-rho**2)/2+(1+rho)*rho))==8*rho/(1+rho)/(1+2*rho)**2
    return dict(root=[str(l),str(h)],upper=str(B),c=str(c),margin=str(1-B*c**3))

def law(w,p):
    out=defaultdict(list)
    for z in product((0,1),repeat=len(w)):
        v=p**sum(z)*(1-p)**(len(w)-sum(z))
        out[sum(x*y for x,y in zip(w,z))].append((z,v))
    for t,s in out.items():
        q=sum(v for _,v in s)
        yield [(z,v/q) for z,v in s]

def gram(s,p,K,R,eta):
    n=len(s[0][0])
    a=[sum((v for z,v in s if z[i]),F()) for i in range(n)]
    b=[1-v for v in a]
    J=[i for i in range(n) if b[i]<=K*p]
    I=[i for i in range(n) if i not in J and a[i]>=eta*p]
    if not J or not I:return None
    def G(i,j):
        return sum((v for z,v in s if z[i] and z[j]),F())-a[i]*a[j]
    def B2(i,j):
        d=G(i,j)
        return d*d/(a[i]*a[j])
    def value(i,j):
        if not b[j]:return F(0)
        cond=a[i]-G(i,j)/b[j]
        assert 0<=cond<=1
        if cond>R*a[i]:return F(0)
        return G(i,j)
    X={(i,j):value(i,j) for i in I for j in J} # before normalisation
    U=sum(X[i,j]**2/(a[i]*a[j]) for i in I for j in J)
    assert U==sum(X[i,j]*G(i,j)/(a[i]*a[j]) for i in I for j in J)
    assert all(abs(X[i,j])<=2*K*R*p*a[i]*a[j] for i in I for j in J)
    # Gram-vector Cauchy inequality (5), with X in place of X_0.
    trace=sum(b[j] for j in J)
    rhs=sum(X[i,j]*X[t,j]*G(i,t)/(a[i]*a[t]*a[j])
            for i in I for t in I for j in J)
    assert U*U<=trace*rhs
    # Frobenius inequality for the full cross block, including diagonals.
    true=sum(B2(i,j) for i in I for j in J)
    assert U<=true and true**2<=sum(B2(i,j) for i in I for j in I)*sum(B2(i,j) for i in J for j in J)
    # The two rank-one quadratic forms underlying (6).
    for xsign in (-1,1):
        low={i:F(xsign**i,i+1) for i in I}
        high={j:F((-xsign)**j,j+1) for j in J}
        def bil(x,y):return sum(x[i]*y[j]*G(i,j) for i in x for j in y)
        assert bil(low,high)**2<=bil(low,low)*bil(high,high)
    return (int(U>0),int(U<true),int(trace>0))

def main():
    vals=[]
    for w in ([1,1,2],[1,2,2,3],[1,2,3,4,5,7,9],[1,1,2,3,3,5,9],
              [1,2,4,7,8,9],[1,2,3,4,5,6,7,8],[-1,1,1,-1,2,-2,3,-4],
              [1,1,1,1,2,3,4,5,6],[1,2,3,4,8,9,12,19,23]):
        for p in (F(1,20),F(1,32),F(1,50)):
            for s in law(w,p):
                if len(s)<2:continue
                for K,R,eta in ((9,3,F(1,4)),(9,16,F(1,32))):
                    r=gram(s,p,K,R,eta)
                    if r is not None:vals.append(r)
    nz,cut,var=map(sum,zip(*vals))
    assert nz and cut and var
    return dict(constant=const(),gram_cases=len(vals),nonzero=nz,clipped=cut,
                positive_trace=var,rank_one_checks=2*len(vals))
if __name__=='__main__':print(json.dumps(main(),indent=2))
