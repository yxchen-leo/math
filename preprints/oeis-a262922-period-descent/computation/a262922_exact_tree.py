"""CRT tree of all possible clocks when R is allowed to vary."""
from math import gcd
from functools import lru_cache
from sys import argv

@lru_cache(None)
def primes(m):
    ps=[]
    k=2
    while k*k<=m:
        if m%k==0:
            ps.append(k)
            while m%k==0:m//=k
        k+=1
    return ps+([m] if m>1 else [])
@lru_cache(None)
def divs(m):
    return [j for j in range(1,m+1) if m%j==0]

def exclude(r,U,b,A,forbid,m,g):
    # R=r+U*k, x=b+A*k. Set k=s+h*k' to enforce g|x.
    t=gcd(A,g)
    if b%t: return
    h=g//t
    s=(-(b//t)*pow(A//t,-1,h))%h
    f={}
    for p,w in forbid.items():
        if h%p==0:
            if s%p in w: return
        else:
            hi=pow(h,-1,p)
            f[p]=frozenset(((i-s)*hi)%p for i in w)
    r+=U*s; U*=h
    b=(b+A*s)//g; A=A*h//g
    for p in primes(m//g):
        if A%p:
            key=(-b*pow(A,-1,p))%p
            f[p]=f.get(p,frozenset())|{key}
            if len(f[p])==p:return
        elif b%p==0:
            return
    if g==1:
        b+=m+r
        A+=U
    return r,U,b,A,f

def deep(a,c,L=80,mode=2,budget=15000):
    # mode 2 requires Z integral at 2. mode 0 requires Z integral everywhere.
    stack=[(1,r,2,1,0,{},0,1,()) for r in (0,1) if (r*a-c)%2]
    best=1
    path=()
    cost=0
    while stack:
        cost+=1
        m,r,U,b,A,f,z,v,w=stack.pop()
        if best<m: best=m;path=w
        if m>L or cost>budget: break
        for g in divs(m):
            h=(g&-g) if mode==2 else g
            if z%h:continue
            opt=exclude(r,U,b,A,f,m,g)
            if opt is None: continue
            if g==1:stack.append((m+1,*opt,z+(a*m+c)*v,v,w+(1,)))
            else:stack.append((m+1,*opt,z//h,v*(g//h),w+(g,)))
    return best,cost,path
if __name__=='__main__':
    top,L,mode=map(int,argv[1:4])
    for a in range(1,top+1):
        total=0
        found=[]
        high=0
        for c in range(a+1,7*a):
            if gcd(a,c)!=1: continue
            best,cost,path=deep(a,c,L,mode)
            if best>L or cost>15000:found.append((c,best))
            high=max(high,best);total+=cost
        print(a,high,total,len(found),found[:8],flush=True)
