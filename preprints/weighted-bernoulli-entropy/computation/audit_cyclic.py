"""Finite consistency checks for the cyclic-group reduction and the Hessian example."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
import json
if not __debug__:
    raise RuntimeError('Do not disable assertions')

@lru_cache(None)
def factors(n):
    assert n>0
    d=2
    out={}
    while d*d<=n:
        while n%d==0:
            n//=d
            out[d]=out.get(d,0)+1
        d+=1+(d>2)
    if n>1:out[n]=1
    return out

def add(log,t,x):
    if not t:return
    x=Q(x)
    assert x>0
    for f,k in factors(x.numerator).items():log[f]+=k*t
    for f,k in factors(x.denominator).items():log[f]-=k*t

def hess(n,p):
    # Direct convolution of polynomials in the perturbation x.
    q=1-p
    u=p*q
    prob={(0,0):Q(1)}
    for d,w in [(1,1),(-1,1)]+[(0,2)]*n:
        v=Counter()
        for (j,a),b in prob.items():
            v[j,a]+=b*q
            v[j+w,a]+=b*p
            if d:
                v[j,a+1]-=b*d
                v[j+w,a+1]+=b*d
        prob=v
    residual=Counter()
    for t in range(2*n+3):
        assert prob[t,1]==0
        add(residual,-prob[t,2],prob[t,0])
    if n==1 and p==Q(1,8):
        extra=residual.copy()
        add(extra,Q(-1,8),Q(256,7))
        assert not any(extra.values())
    add(residual,-2,(1-2*u)/(2*u))
    b=[comb(n,i)*p**i*q**(n-i) for i in range(n+1)]
    for a,c in zip(b+[0],[0]+b):
        v=(q*q*a+p*p*c)/(1-2*u)
        if a:add(residual,a,a/v)
        if c:add(residual,c,c/v)
    assert not any(residual.values())

def carry(n,p,N):
    w=(0,1,N-1,N-1,N//2)
    q=1-p
    K=Counter()
    for x in product((0,1),repeat=len(w)):
        value=sum(a*b for a,b in zip(w,x))
        K[value%N,value//N]+=p**sum(x)*q**(len(w)-sum(x))
    D=max(k for y,k in K)
    b=[comb(n,j)*p**j*q**(n-j) for j in range(n+1)]
    common=sum(min(b[j-k] if 0<=j-k<=n else 0 for k in range(D+1)) for j in range(n+D+1))
    assert 1-common<=D*max(b)
    # Check the lifted support and its probabilities against direct convolution.
    lhs=Counter()
    for (y,k),v in K.items():
        for j,z in enumerate(b):lhs[y+N*(j+k)]+=v*z
    rhs={0:1}
    for i in w+(N,)*n:
        t=Counter()
        for j,z in rhs.items():
            t[j]+=q*z
            t[j+i]+=p*z
        rhs=t
    assert lhs==rhs

def check():
    nc=nh=0
    for n in range(1,9):
        for p in sorted({Q(i,j) for j in range(2,11) for i in range(1,j)}):
            hess(n,p);nh+=1
            for N in (2,3,4,5,7,11):
                carry(n,p,N);nc+=1
    return dict(hessians=nh,carry_tests=nc,common_p='1/8',weights=[1,1,2],direction=[1,-1,0],
                positive_derivative='log(256/7)/4')
if __name__=='__main__':
    print(json.dumps(check(),indent=2))
