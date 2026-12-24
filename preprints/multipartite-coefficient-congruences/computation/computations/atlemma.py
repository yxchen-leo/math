"""Exact tests of the local coefficient lemma in HigherPowers.md.
Computes whole polynomials without any p-adic pruning or multinomial grouping.
"""
from math import comb, factorial, prod
from itertools import product, combinations_with_replacement
from functools import lru_cache
from atchecks import binary, general
from at4 import coeff

def valuation(x,p):
    if x==0:return 10**9
    d=0
    while x%p==0:
        d+=1
        x//=p
    return d

def row(caps,r):
    # Store all coefficients with total y degree sum(caps)-r.
    d=sum(caps)-r
    out={}
    for v in product(*(range(1+x) for x in caps[:-1])):
        j=d-sum(v)
        if not 0<=j<=caps[-1]:continue
        t=(*v,j)
        out[t]=(-1)**d*prod(comb(n,u) for n,u in zip(caps,t))
    return out

def repeat(poly,n):
    # Exponents pack into integers with non-overlapping coordinate slices.
    w=(1+max(max(t) for t in poly)*n).bit_length()
    h=len(next(iter(poly)))
    f={sum(u<<(w*j) for j,u in enumerate(t)):c for t,c in poly.items()}
    m={0:1}
    for _ in range(n):
        p={}
        for t,c in f.items():
            for u,v in m.items():
                p[t+u]=p.get(t+u,0)+c*v
        m=p
    return {tuple((t>>(w*j))%2**w for j in range(h)):x for t,x in m.items()}

def lemma(caps,r,p,a):
    f=repeat(row(caps,r),p**a)
    u=repeat(row(tuple(x*p for x in caps),r*p),p**(a-1))
    k=z=0
    for v in f.keys()|u.keys():
        s=min([a]+[valuation(x,p)-valuation(q,p) for q,x in zip(caps,v)])
        s=max(0,s)
        bound=a+max(0,s-int(p==2))
        c=f.get(v,0)-u.get(v,0)
        if c%p**bound:
            raise ArithmeticError((p,a,caps,r,v,bound,c))
        k+=1
        z+=int(c!=0 and s>0)
    return k,z

def local():
    for p,a,powers,width,maxsum in [(2,1,3,5,16),(2,2,3,4,14),(2,3,3,4,9),
                                    (2,4,3,3,9),(3,2,2,4,8),(3,3,2,3,7),
                                    (5,2,2,3,7),(7,2,1,3,5)]:
        count=k=z=0
        for h in range(2,width+1):
            for caps in combinations_with_replacement([p**j for j in range(powers+1)],h):
                if sum(caps)>maxsum:continue
                for r in range(1,sum(caps)//2+1):
                    m,n=lemma(caps,r,p,a)
                    count+=1;k+=m;z+=n
        print(p,a,'cases',count,'coefficients',k,'nonzero with s>0',z,flush=True)

def adjacent():
    # The small seed values below are regenerated, not read from logs.
    A={(2,n):binary(n) for n in range(2,15,2)}
    for k in range(3,8):
        A[k,2]=general(k,2)
        A[k,4]=coeff(k)[0]
    A[3,6]=general(3,6)
    A[3,8]=general(3,8)
    checked=0
    for (k,n),v in sorted(A.items()):
        for p in [2,3,5,7]:
            if n%(2*p)!=0 or (k,n//p) not in A:continue
            a=valuation(n//2,p)
            b=2*a-min(a//2,valuation(factorial(k-1),p))
            d=valuation(v-A[k,n//p],p)
            assert d>=b
            print('k n p a lower_bound actual',k,n,p,a,b,d,flush=True)
            checked+=1
    print('adjacent comparisons',checked)
if __name__=='__main__':
    local()
    adjacent()
    print("PASS")
