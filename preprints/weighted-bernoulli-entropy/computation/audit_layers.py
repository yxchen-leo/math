"""Exact fixed-size identities and a finite population curvature comparison."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, combinations, product
from math import comb
from pathlib import Path
import json, sys
from audit_graph import log_sum


@lru_cache(None)
def prime_factors(n):
    assert n>=1
    z=Counter()
    j=2
    while j*j<=n:
        while n%j==0:
            n//=j
            z[j]+=1
        j+=1
    if n!=1:z[n]+=1
    return z


def add(c,d,scale=1):
    for k,v in d.items(): c[k]+=v*scale
    return c


def lg(c,x,w=1):
    x=Q(x)
    add(c,prime_factors(x.numerator),w)
    add(c,prime_factors(x.denominator),-w)
    return c


def H(C):
    mass=sum(C.values())
    z=lg(Counter(),mass,mass)
    for v,n in Counter(C.values()).items():lg(z,v,-v*n)
    return add(Counter(),z,Q(1,mass))


def I(C):
    # C is the joint count of A, B, S. Evaluate I(A;B|S).
    a,b,s=Counter(),Counter(),Counter()
    for (i,j,x),n in C.items():
        a[i,x]+=n
        b[j,x]+=n
        s[x]+=n
    return add(add(add(H(a),H(b)),H(C),-1),H(s),-1)


def entropy_layers(w):
    C=[Counter({0:1})]+[Counter() for _ in w]
    for i,z in enumerate(w):
        for j in range(i,-1,-1):
            C[j+1].update({k+z:n for k,n in C[j].items()})
    return list(map(H,C))


def identity(w):
    n=len(w)
    F=entropy_layers(w)
    minus=[entropy_layers(w[:i]+w[i+1:]) for i in range(n)]
    L=[None]+[add(F[k].copy(),sum0(minus[i][k-1] for i in range(n)),Q(-1,n))
              for k in range(1,n+1)]
    for k in range(1,n+1):
        u=add(F[k].copy(),F[k-1],-1)
        assert u==add(L[k].copy(),L[n-k+1],-1)
        if k==n:break
        a,b,c=Counter(),Counter(),Counter()
        for i in range(n):
            for j in range(n):
                if i==j:continue
                for rest in combinations([w[r] for r in range(n) if r not in (i,j)],k-1):
                    s=sum(rest)
                    a[i,j,s]+=1
                    b[i,j,s+w[i]]+=1
                    c[i,j,s+w[i]+w[j]]+=1
        assert add(add(F[k+1].copy(),F[k-1]),F[k],-2)==add(add(add(Counter(),I(b),2),I(a),-1),I(c),-1)
    return F,L


def sum0(items):
    a=Counter()
    for b in items:add(a,b)
    return a


def example():
    F,L=identity((1,2,2,3,3,4))
    assert Q(8259,100000)<log_sum(0,L[4])[0]<log_sum(0,L[4])[1]<Q(8260,100000)
    assert Q(8990,100000)<log_sum(0,L[5])[0]<log_sum(0,L[5])[1]<Q(8991,100000)
    for k in range(1,6):
        assert log_sum(0,add(add(F[k+1].copy(),F[k-1]),F[k],-2))[1]<0
    return {str(k):{str(x):str(y) for x,y in sorted(L[k].items()) if y} for k in (4,5)}


def encoding():
    # Explicit instance of Y1. A signed input, independent copies, and a spare bit.
    w=[-1,1,2]
    v=w+[6*x for x in w]+[0]
    t=[1,2,4,8,16,32,64]
    N=len(t)
    L=1+sum(2**j*comb(N,j) for j in range(1,4))
    C=N*L+1
    u=[C*a+b for a,b in zip(v,t)]
    M=10**5*max(map(abs,u))
    z=[M+a for a in u]
    assert (max(z)-min(z))*10000<min(z)
    for mask in product((0,1),repeat=N):
        def dot(w):return sum(a*b for a,b in zip(w,mask))
        y=dot(z)
        k=(2*y+M)//(2*M)
        t0=(y-M*k)%C
        y0=(y-M*k-t0)//C
        assert (k,t0,y0)==(sum(mask),dot(t),dot(v))
        v0=(y0+1)%6-1
        assert v0==dot(w) and (y0-v0)//6==sum(a*b for a,b in zip(w,mask[3:]))
    return 2**N


def H_hyper(w,M,k):
    C=Counter()
    h=len(w)
    for mask in product((0,1),repeat=h):
        # The unused zeros can be chosen arbitrarily.
        y=sum(a*b for a,b in zip(w,mask))
        C[y]+=comb(M-h,k-sum(mask))
    assert sum(C.values())==comb(M,k)
    # Each output has probability num/(M)_h. Avoid factoring huge binomials.
    total=1
    for j in range(h):total*=M-j
    z=Counter()
    for y,n in C.items():
        x=Q(n,comb(M,k))
        assert (total*x).denominator==1
        z[x]-=x
    return z


def curvature(w,p):
    c,g,h=Counter(),Counter(),Counter()
    for mask in product((0,1),repeat=len(w)):
        y=sum(a*b for a,b in zip(w,mask))
        a=sum(mask)
        b=len(w)-a
        x=p**a*(1-p)**b
        r=a/p-b/(1-p)
        c[y]+=x
        g[y]+=x*r
        h[y]+=x*(r*r-a/p**2-b/(1-p)**2)
    assert sum(g.values())==sum(h.values())==0
    z=Counter()
    for y in c:z[c[y]]-=h[y]
    return -sum(g[y]**2/c[y] for y in c),z


def enclosure(a,b,scale=10**7):
    l=a*scale
    r=b*scale
    return [l.numerator//l.denominator,-((-r.numerator)//r.denominator)]


def convergence():
    w=[1,1,2,3,4,-5]
    p=Q(2,5)
    a,b=log_sum(*curvature(w,p))
    out={'unit':'1e-7','weights':w,'p':str(p),'limit':enclosure(a,b)}
    last=None
    for M in [40,80,160,320,640]:
        k=int(M*p)
        z=Counter()
        for v,t in [(-1,1),(0,-2),(1,1)]:add(z,H_hyper(w,M,k+v),t*M*M)
        c,d=log_sum(0,z)
        err=max(abs(d-a),abs(b-c))
        if last is not None:assert err<last
        last=err
        out[str(M)]=enclosure(c,d)
    return out


if __name__=='__main__':
    checked=cases=0
    for n in range(2,7):
        for w in combinations_with_replacement(range(4),n):
            identity(w)
            cases+=1
            checked+=n-1
    out=dict(models=cases,differences=checked,conditional_information=example(),
             encoded_subsets=encoding(),convergence=convergence())
    f=Path(__file__).resolve().parent/'data'/'audit_layers.json'
    if '--write' in sys.argv:
        f.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        assert out==json.loads(f.read_bytes())
    print('OK',cases,checked,out['convergence'])
