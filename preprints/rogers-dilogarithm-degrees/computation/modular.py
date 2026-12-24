"""Independent finite sieve, using factor degrees and endpoint data modulo primes.
Default mode needs only Python 3.10+. --fast uses python-flint only over finite
fields. --limit N stops after N arrays for timing. The full run has no limit.
"""
from exceptional import WITNESSES,exclude,trim
from math import comb,isqrt
from functools import lru_cache
from collections import Counter
from time import monotonic
from itertools import product
import argparse

def candidates(H=47):
    # Order each triple (i,j,-i-j) by the two explicit coordinates.
    # Avoid dependence on a chosen list of row representatives.
    for a in range(-H,H+1):
        for b in range(max(-H,-H-a),min(H,H-a)+1):
            if max(a,b)<=0 or (a-b)%6 not in (1,5):continue
            for c in range(max(-H,a-H),min(H,a+H)+1):
                # Also impose d>=a to take simultaneous reflection into account.
                low=max(-H,-H-c,b-H,a+b-c-H,a)
                high=min(H,H-c,b+H,a+b-c+H)
                for d in range(low+(a-b+c-low)%6,high+1,6):
                    if a==d and b>c or max(c,d)<=0:continue
                    m=b*c-a*d
                    if m<3:continue
                    B=max(abs(j) for j in (a,b,a+b,c,d,c+d,a-c,b-d,a+b-c-d))
                    assert B<=H
                    if m<8*B:yield a,b,c,d

@lru_cache(None)
def binomial(n):
    return tuple((-1)**k*comb(n,k) for k in range(n+1))

def polynomial(row):
    a,b,c,d=row
    r,s=max(0,-a,-c),max(0,-b,-d)
    F=[0]*(r+s+max(0,a+b,c+d)+1)
    for i,j,e in ((r,s,-1),(a+r,b+s,1),(c+r,d+s,1)):
        for k,v in enumerate(binomial(j)):F[i+k]+=e*v
    assert trim(F)
    return F

def quotient(F,G,optional=False):
    assert G[-1]==1 and len(G)<=len(F)
    H=F[:]
    v=len(F)-len(G)+1
    Q=[0]*v
    for i in range(v-1,-1,-1):
        c=Q[i]=H[i+len(G)-1]
        for j,x in enumerate(G):H[i+j]-=c*x
    if optional and any(H):return None
    assert not any(H) and Q[-1]
    return Q

def norm(F):
    # At exp(pi*i/3) we have u^2=u-1, u^3=-1.
    a,b,c=(sum(F[i::6])-sum(F[i+3::6]) for i in range(3))
    return (a-c)**2+(a-c)*(b+c)+(b+c)**2

@lru_cache(None)
def poss(N,degree):
    data=set()
    for i in range(1,isqrt(N)+1):
        if N%i:continue
        for n in (i,N//i):
            for k in range(4,degree+1):
                if n*n<=3**k:break
                for a,b in product((1,-1),repeat=2):
                    data.add((k,a,b,n))
    return data

def flint_factors(F,p,D):
    from flint import nmod_poly
    H=nmod_poly([a%p for a in F],p)
    lead,fac=H.factor()
    K=nmod_poly([int(lead)],p)
    for f,e in fac:
        K*=f**e
        if f.degree()<=D:
            assert f.degree()>0 and f[f.degree()]==1
            yield [int(x) for x in f.coeffs()],e
    assert K==H

def reduce_mod(F,p,data,factors):
    H=trim([a%p for a in F])
    # A primitive candidate stays monic in every characteristic.
    if not H:return data
    D=max(k for k,_,_,_ in data)
    residues={(0,1,1,1)}
    for A,e in factors(H,p,D):
        d=len(A)-1
        a,b,n=A[0],sum(A)%p,norm(A)%p
        if not a or not b:continue
        old=tuple(residues)
        for i in range(1,min(e,D//d)+1):
            x,y,z=pow(a,i,p),pow(b,i,p),pow(n,i,p)
            residues.update((k+i*d,u*x%p,v*y%p,h*z%p) for k,u,v,h in old if k+i*d<=D)
    return {(k,a,b,n) for k,a,b,n in data if (k,a%p,b%p,n%p) in residues}

def obstruction(F,factors):
    for attempt in range(2):
        N=norm(F)
        assert N>0
        data=poss(N,len(F)-1)
        if not data:return 'size'
        for p in (7,11,13,5,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            data=reduce_mod(F,p,data,factors)
            if not data:return p if not attempt else 'stripped'
        # A product containing a quadratic or a cubic can survive all
        # modular tests. Remove only factors of degree strictly below four.
        for G in ([1,-3,1],[-1,1,1],[-1,0,1,1],[-1,-1,1],[1,-3,2,1]):
            assert len(G)<=4 and G[-1]==1
            while len(F)>=len(G):
                Q=quotient(F,G,optional=True)
                if not Q:break
                F=Q
    raise ArithmeticError((F,N,data))

def verify(fast=False,limit=0):
    if fast:
        factors=flint_factors
    else:
        from finite_fields import small_factors
        factors=small_factors
    stats=Counter()
    checked=set()
    start=monotonic()
    for count,row in enumerate(candidates(),1):
        F=polynomial(row)
        assert norm(F)==0
        while norm(F)==0:F=quotient(F,[1,-1,1])
        if row in WITNESSES:
            F=quotient(F,exclude(row))
            checked.add(row)
        stats[obstruction(F,factors)]+=1
        if count%2500==0:
            print(count,dict(stats),round(monotonic()-start,1),'s',flush=True)
        if limit and count>=limit:break
    assert sum(stats.values())==count
    if not limit:
        assert checked==WITNESSES.keys() and count==99077
    print('complete',count,'arrays,',len(checked),'exceptional factors,',
          dict(stats),round(monotonic()-start,1),'s',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fast',action='store_true')
    ap.add_argument('--limit',type=int,default=0)
    verify(**vars(ap.parse_args()))
