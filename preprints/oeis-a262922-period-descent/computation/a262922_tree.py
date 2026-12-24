"""Small-coefficient sieve for a putative first slope A/d, c=R*A-d.
The modulus m is the column. Only some coprimality constraints are retained.
"""
from math import gcd
from functools import lru_cache
from sys import argv

@lru_cache(None)
def options(M,m,t):
    # A division by g has g|m. The new ordinate u must be
    # coprime to m/g and satisfy g*u=t modulo M.
    return [(g,u) for g in range(2,m+1) if m%g==0 for u in range(M)
            if g*u%M==t and gcd(u,gcd(m//g,M))==1]

def deep(M,a,c,r,L,odd_only=True,budget=100000):
    stack=[(1,1,0,1,())]
    best=1
    path=()
    cost=0
    while stack:
        cost+=1
        m,t,z,v,w=stack.pop()
        if best<m: best=m;path=w
        if m>L or cost>budget: break
        if gcd(t,gcd(m,M))==1:
            stack.append((m+1,(t+m+r)%M,z+(a*m+c)*v,v,w+(1,)))
        for g,u in options(M,m,t):
            h=(g&-g) if odd_only else g
            if z%h==0:
                stack.append((m+1,u,z//h,v*(g//h),w+(g,)))
    return best,cost,path

def summary(M,L,maxa,odd_only=True):
    for a in range(1,maxa+1):
        for c in range(a+1,7*a):
            tests={r:deep(M,a,c,r,L,odd_only) for r in range(M)
                if (r*a-c)%2 and gcd(a,c)%2 and (odd_only or gcd(a,c)==1)}
            if not tests: continue
            ok=[r for r,v in tests.items() if v[0]>L or v[1]>100000]
            print(a,c,'max',max(v[0] for v in tests.values()),'open',len(ok),str(ok[:8]),'cost',sum(v[1] for v in tests.values()),flush=True)
if __name__=='__main__':
    summary(*map(int,argv[1:]))
