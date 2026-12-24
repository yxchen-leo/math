"""Exact checks of the Hessian formulas in 不同概率下的碰撞.md.
The analytic arguments do not depend on these finite tests.
"""
from collections import Counter
from itertools import product
from math import prod,factorial
from fractions import Fraction as Q
from audit_cyclic import add
import json
if not __debug__:raise RuntimeError("Enable assertions")

def direct(weights,p,dp):
    # Degree two Taylor coefficients about a line in the probability cube.
    f={0:(Q(1),Q(0),Q(0))}
    for w,r,x in zip(weights,p,dp,strict=True):
        g={}
        for k,(a,b,c) in f.items():
            for j,t,d in [(k,1-r,-x),(k+w,r,x)]:
                A,B,C=g.get(j,(0,0,0))
                g[j]=(A+t*a,B+t*b+d*a,C+t*c+d*b)
        f=g
    assert list(map(sum,zip(*f.values())))==[1,0,0]
    # Return -H'' as a rational constant plus a linear form in logs of primes.
    rat=0;terms=Counter()
    for a,b,c in f.values():
        assert a>0
        rat+=b*b/a
        add(terms,2*c,a)
    return rat,terms,len(f)

def integral(ts):
    v=[1]
    for t in ts:
        v=[x+t*y for x,y in zip(v+[0],[0]+v)]
    return sum(Q(x,i+1) for i,x in enumerate(v))

def single(p,x):
    n=len(p)
    q=[1-r for r in p]
    a=prod(p);b=prod(q);C=a*b/(a+b)
    u=[r*s for r,s in zip(p,q)]
    w=[1<<i for i in range(n-1)]+[1-2**(n-1)]
    rat,z,size=direct(w,p,[v*t for v,t in zip(u,x)])
    assert size==2**n-1
    assert rat==sum(v*t*t for v,t in zip(u,x))-C*sum(x)**2
    for r,l in [(q,a),(p,b)]:
        y=[v*t for v,t in zip(r,x)]
        add(z,-l*(sum(y)**2-sum(t*t for t in y)),(a+b)/l)
    assert not any(z.values())
    # Verify the integral formula for the complete diagonal allocation.
    s=[y/v for v,y in zip(p,q)]
    for i in range(n):
        diag=Q(0)
        for j in range(n):
            if i==j:continue
            t=[s[k] for k in range(n) if k!=i and k!=j]
            I=integral(t);J=integral([1/r for r in t])
            assert I**2>=prod(t) and J**2*prod(t)>=1
            diag+=q[i]*s[j]*I+p[i]*J/s[j]
        assert diag==u[i]/C-1

def binary(a,b,p):
    d=2**a;N=2**b;u=p*(1-p)
    bg=[2**j for j in range(a+b+1) if j!=a]
    weights=[d-1,d]+bg
    assert len(set(weights))==len(weights)
    rat,z,size=direct(weights,[p,p]+[Q(1,2)]*len(bg),[1,-1]+[0]*len(bg))
    assert size==2*d*N+d-1 and rat==Q(1,d*u)
    add(z,Q(4*(d-1)*(N-1),d*N),(1-2*u)/(2*u))
    add(z,Q(-4*(d-1),d*N),2)
    assert not any(z.values())

def translated(n,p):
    q=1-p;u=p*q
    w=list(range(4,4*n+4,2))
    rat,z,_=direct([1,3]+w,[p]*(len(w)+2),[1,-1]+[0]*len(w))
    f={0:Q(1)}
    for x in w:
        g=Counter()
        for k,a in f.items():g[k]+=q*a;g[k+x//2]+=p*a
        f=g
    assert sum(f.values())==1
    add(z,4,(1-2*u)/(2*u))
    eps=fisher=Q(0)
    for k in range(max(f)+3):
        a,b,c=f[k],f[k-1],f[k-2]
        eps+=Q(abs(a-b),2)
        if a+b:
            fisher+=(a-b)**2/(a+b)
            for t in a,b:
                if t:add(z,2*t,2*t/(a+b))
        if a+c:
            E=(q*q*a+p*p*c)/(1-2*u)
            for t in a,c:
                if t:add(z,-2*t,t/E)
    assert rat==fisher/u and not any(z.values())
    assert fisher<=2*eps and u*(n+1)*eps**2<=1

def run():
    assert 2*sum(Q(9,16)**j/j for j in range(1,12,2))>Q(127,100)
    assert sum(Q(7,10)**j/factorial(j) for j in range(5))>2
    lower=(12*(3*Q(127,100)-Q(7,10))-Q(256,7))/16
    assert lower>0
    nl=nm=nn=0
    for n in range(2,9):
        for j in range(25):
            p=[Q(1+(j*j+3*j*i+i*i)%5,6) for i in range(n)]
            x=[Q((j*j+i*j+3*i+2)%11-5,1+(i%3)) for i in range(n)]
            single(p,x);nl+=1
    for p in sorted({Q(i,j) for j in range(2,9) for i in range(1,j)}):
        for a in range(2,6):
            for b in range(1,5):binary(a,b,p);nm+=1
        for n in range(1,5):translated(n,p);nn+=1
    return dict(single=nl,distinct_binary=nm,distinct_pairs=nn,
                weights=[1,2,3,4,8,16],probabilities=['1/2','1/2','1/8','1/8','1/2','1/2'],
                direction=[0,0,1,-1,0,0],strict_lower=str(lower))
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
