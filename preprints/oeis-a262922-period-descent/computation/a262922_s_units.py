"""Modular searches in a hypothetical part of a window free of 2-loss.
Artificial y1 runs over units away from the shifted primes and 2, or R + such a unit.
"""
from math import gcd,lcm
from functools import lru_cache
from a262922_phase import v2
@lru_cache(None)
def divs(i):return tuple(d for d in range(1,i+1,2) if i%d==0)
def search(R,b,M,L=60,allowshift=True,maxnodes=20000,init=None,check_units=False):
    # y is known mod m initially. If m becomes 1, any future y is allowed.
    @lru_cache(None)
    def extend(i,v,m):
        return tuple((g, v//gcd(g,m)*pow(g//gcd(g,m),-1,m//gcd(g,m))%(m//gcd(g,m)),m//gcd(m,g)) for g in divs(i) if v%gcd(m,g)==0 and (lambda d:d==d&-d)(gcd(v//gcd(m,g),gcd(i//g,m//gcd(m,g)))))
    st={(1,y%M,M,p,0) for y in (init or [f+(1<<j) for j in range(v2(M)+1) for f in ([0,R] if allowshift else [0])]) for p in [0,1]}
    peak=0
    for i in range(1,L+1):
        T=set()
        n=v2(b+i)
        for _,v,m,p,r in st:
            # allow odd g precisely insofar as the residue modulus m sees it
            for g,w,u in extend(i,v,m):
                if p or n==0:
                    if g==1:T.add((i+1,(w+R+i)%u,u,(p+R+b+i)%2,r))
                    else:T.add((i+1,w,u,p,r))
                else:
                    k=v2(u)
                    lim=min(n,k if w==0 else v2(w))
                    for e in range(1,lim+1):
                        for j in ((0,1) if e==n or e>=k else (1,)):T.add((i+1,w>>e,u>>e,j,r))
                    if k==0:return i,-1,1
        st=T
        if not st:return i,peak,0
        peak=max(peak,len(st))
        if peak>maxnodes:return i,peak,len(st)
    return L+1,peak,len(st)
if __name__=='__main__':
    from sys import argv
    R,L=map(int,argv[1:3])
    for n in range(2,30,2):
        M=2**n
        for i in range(3,n+1,2):M=lcm(M,i)
        print(R,n,M,min((search(R,b,M,L),b) for b in (1,3,5,7,9)),flush=True)
