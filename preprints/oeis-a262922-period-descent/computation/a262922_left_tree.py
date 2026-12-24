"""Relaxed inverse trace around clock zero, with z=d*lambda-A*y.
Each real interval is scaled by its positive (small) denominator.
"""
from functools import lru_cache
from math import gcd
from a262922_exact_tree import divs

def advance(a,c,r,t,m,z,lo,hi,M):
    for g in divs(m):
        if g==1:
            v=(t+m-r)%M
            if gcd(v,gcd(m,M))>1:continue
            w=z+c-a*m
            low=(lo[0]-lo[1],lo[1])
            high=(hi[0]-hi[1],hi[1])
        else:
            if gcd(t,gcd(m//g,M))>1:continue
            v=t*g%M
            w=z*g
            low=lo[0]*g,lo[1]
            high=hi[0]*g,hi[1]
        if w<=0 or w>=(m+6)*6*a+6*a:continue
        if high[0]>6*high[1]:high=(6,1)
        if low[0]<0:low=(0,1)
        # 0 < w-(m*a-c)*L < 6*a*(L+1)
        k=m*a-c
        if k>0 and high[0]*k>=w*high[1]: high=w,k
        if k+6*a>0 and low[0]*(k+6*a)<(w-6*a)*low[1]:low=w-6*a,k+6*a
        if low[0]*high[1]>=high[0]*low[1]: continue
        yield g,v,w,low,high

def test(a,c,r,t,M=42,L=64,budget=500000):
    stack=[(1,t,0,(1,1),(6,1),())]
    best=0
    path=()
    n=0
    while stack:
        m,x,z,low,high,gs=stack.pop()
        n+=1
        if m>best:best=m;path=gs
        if m>L or n>=budget: break
        for g,v,w,lo,hi in advance(a,c,r,x,m,z,low,high,M):
            stack.append((m+1,v,w,lo,hi,gs+(g,)))
    return best,n,path

def stats(a,c,M,L):
    best=cost=0
    openings=[]
    for r in range(M):
        if (r*a-c)%2==0:continue
        for t in range(M):
            if gcd(t,gcd(r*a-c,M))>1:
                # A centre division can cause an increase of D.
                # gcd(t,d)>1 is possible; no pruning here.
                pass
            m,n,path=test(a,c,r,t,M,L)
            cost+=n;best=max(best,m)
            if m>L or n>=500000:openings.append((r,t))
    print(a,c,M,L,'max',best,'cost',cost,'open',len(openings),openings[:6],flush=True)
if __name__=='__main__':
    from sys import argv
    for c in range(2,7):
        stats(1,c,int(argv[1]),int(argv[2]))
