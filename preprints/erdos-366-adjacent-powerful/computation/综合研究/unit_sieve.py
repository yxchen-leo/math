"""Exact, independently replayable certificates for binary cubics of value 1.

Input is [u,v,w,z] and [h,U,V,xi]. Elements of Q[T]/W are given as
[den,c0,c1,c2]. No assumptions on a class group, fundamental units, GP,
or the correctness of the program producing these numbers are needed.
An inconclusive test returns None or raises, NEVER a no-solution result.
"""
import math
from math import gcd,isqrt,lcm
from functools import lru_cache
from itertools import product


def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))


def factors(n):
    assert n>=1
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=1
    if n>1:yield n


def mult(W,x,y):
    a,b,c=W
    u,v,w=x
    r,s,t=y
    z=w*t
    j=w*s+v*t-a*z
    return (u*r-c*j,u*s+v*r-b*j-c*z,u*t+v*s+w*r-a*j-b*z)


def move(W,x):
    a,b,c=W
    u,v,w=x
    return (-c*w,u-b*w,v-a*w)


def integral_norm(W,V):
    d,*x=V
    assert d>0 and len(x)==3
    a,b,c=x
    r,s,t=move(W,x)
    j,k,l=move(W,(r,s,t))
    assert (a+s+l)%d==0
    assert (a*s+a*l+s*l-r*b-j*c-k*t)%(d*d)==0
    n=a*(s*l-k*t)-r*(b*l-k*c)+j*(b*t-s*c)
    z,res=divmod(n,d**3)
    assert not res
    return z


@lru_cache(maxsize=8192)
def roots(W,p):
    a,b,c=W
    return tuple(x for x in range(p) if (((x+a)*x+b)*x+c)%p==0)


def reduce(V,p):
    d,a,b,c=V
    inv=pow(d,-1,p)
    return a*inv%p,b*inv%p,c*inv%p


def at(u,r,p):
    a,b,c=u
    return ((c*r+b)*r+a)%p


def rowspace(S,row,l):
    vec=list(row)
    for i,t in enumerate(vec):
        if t:
            if i not in S:
                f=pow(t,-1,l)
                S[i]=[f*b%l for b in vec]
                return True
            vec[:]=[(a-t*b)%l for a,b in zip(vec,S[i])]
    return False


def independent(W,avoid,cols,l,check=None,cap=30000):
    assert prime(l)
    if l==2:
        cols=[[1,-1,0,0],*cols]
    basis={}
    source=range(l+1,cap+1,l) if check is None else check
    witness=[]
    for p in source:
        if check is None and (avoid%p==0 or not prime(p)):continue
        assert p>=3 and (p-1)%l==0 and avoid%p and prime(p)
        rr=roots(W,p)
        if not rr:continue
        exp=(p-1)//l
        g=next(a for b in range(2,p) if (a:=pow(b,exp,p))!=1)
        group={pow(g,i,p):i for i in range(l)}
        assert len(group)==l
        read=[reduce(c,p) for c in cols]
        for r in rr:
            row=[group[pow(at(c,r,p),exp,p)] for c in read]
            if rowspace(basis,row,l):
                if not witness or witness[-1]!=p:witness.append(p)
                if len(basis)==len(cols):
                    return witness
    return None


def data(form,guess):
    u,v,w,z=form
    assert u!=0 and len(guess)==4
    h,U,V,E=guess
    assert type(h)==int and 1<=h<=10**6
    for vec in [U,V,E]:
        assert len(vec)==4 and all(type(x)==int for x in vec)
    W=(v,u*w,u*u*z)
    a,b,c=W
    disc=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    assert disc>0
    avoid=abs(2*disc*u*U[0]*V[0]*E[0])
    irr=next(p for p in range(2,2000) if prime(p) and not roots(W,p))
    assert abs(integral_norm(W,U))==abs(integral_norm(W,V))==1
    assert abs(integral_norm(W,[E[0],*(t*(u**h) for t in E[1:])]))==abs(u)**h
    y=E[1:]
    for _ in range(h):
        y=move(W,y)
    integral_norm(W,[E[0],*y])
    return W,avoid,irr


def progression(W,guess,p,S,M):
    rr=roots(W,p)
    assert len(rr)==3
    U,V,E=[reduce(t,p) for t in guess[1:]]
    # Interpolate the coefficient of T^2 at the three distinct roots of W.
    # Work projectively, dividing the three terms by the last unit value.
    C=[(rr[(i+1)%3]-rr[(i+2)%3])*pow(at(E,r,p),-1,p)%p for i,r in enumerate(rr)]
    L=p-1
    def tab(Q,j):
        x=at(Q,rr[j],p)*pow(at(Q,rr[2],p),-1,p)%p
        assert x
        a=[1]
        for _ in range(1,L):
            a.append(a[-1]*x%p)
        return a
    a,b,c,d=tab(U,0),tab(U,1),tab(V,0),tab(V,1)
    C0,C1,C2=C
    q=L//gcd(M,L)
    out=[]
    for x,y in S:
        for i in range(x,x+q*M,M):
            r=C0*a[i%L]%p
            s=C1*b[i%L]%p
            for j in range(y,y+q*M,M):
                t=j%L
                if (r*c[t]+s*d[t]+C2)%p==0:
                    out.append((i,j))
    return out,M*q


def solve(form,guess,cert=None,bound=2000,limit=2000000,report=False):
    """Return a certificate only for a proven empty set of integer solutions."""
    W,avoid,irr=data(form,guess)
    h,U,V,E=guess
    if h>1:
        targets=list(factors(h)) if cert is None else [cert['ell']]
        for l in targets:
            assert h%l==0
            row=independent(W,avoid,[U,V,E],l,None if cert is None else cert['primes'])
            if row:
                return dict(irreducible=irr,ell=l,primes=row)
        return None

    if cert is None:
        split=[p for p in range(3,bound+1,2) if prime(p) and avoid%p and len(roots(W,p))==3]
    else:
        split=cert['split'].copy()
    S=[(0,0)]
    M=1
    ranks={}
    log=[]
    while split and S:
        if cert is None:
            def cost(p):
                q=(p-1)//gcd(p-1,M)
                # Penalize new large prime factors of the exponent.
                penalty=math.prod(t*t for t in factors(q) if t>=13)
                return q*q*penalty/p
            p=min(split,key=cost)
            split.remove(p)
        else:
            p=split.pop(0)
        assert prime(p) and avoid%p and len(roots(W,p))==3
        q=(p-1)//gcd(p-1,M)
        if cert is None and len(S)*q*q>limit:continue
        ok=True
        for l in factors(p-1):
            key=str(l)
            if key not in ranks:
                row=independent(W,avoid,[U,V],l,None if cert is None else cert['ranks'][key])
                if not row:
                    ok=False
                    break
                ranks[key]=row
        if not ok:
            if cert is not None:raise ValueError('invalid rank certificate')
            continue
        S,M=progression(W,guess,p,S,M)
        log.append(p)
        if report:print(p,q,len(S),M,flush=True)
    if S:
        return None
    return dict(irreducible=irr,split=log,ranks={str(l):ranks[str(l)] for l in factors(M)})


def replay(form,guess,cert):
    assert __debug__ and cert and solve(form,guess,cert)==cert
    return True

