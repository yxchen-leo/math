"""Exploratory backward recurrence to the first reset.
z = (K+E) * slope - actual input, x = actual input mod M.
"""
from math import gcd
from functools import lru_cache
from a262922_phase import v2
C=1<<30
@lru_cache(None)
def divs(n):
    return tuple(j for j in range(2,n+1) if n%j==0)

def reverse(R,h,E,M=2,L=3,watch=False):
    F=E-R
    # K and M-h coincide at 2, K vanishes at every other prime
    W=M&-M
    K=next(i for i in range(M) if (i+h)%W==0 and i%(M//W)==0)
    cur={(0,x) for x in range(M)}
    cost=0
    for i in range(E-1,L-1,-1):
        if not cur:return i+1,cost,[]
        cost+=len(cur)
        cap=6*(max(F-i,0)+7)
        c=K+i
        g0=gcd(C,i-h)*(i//gcd(C,i))
        nxt=set()
        for z,x in cur:
            y=(x-c-R)%M
            if i+R-6<E and gcd(y,gcd(c,M))==1:
                nxt.add((z-F+i,y))
            for d in divs(g0):
                if d*z>=cap:break
                # d|clock. For odd p, gcd(X/d,clock/d)=1 detected if p|i/d_odd.
                if gcd(x,gcd(g0//d,M))==1:nxt.add((z*d,d*x%M))
        cur={(z,x) for z,x in nxt if (i>F or z>0) and 0<=z<cap}
        if watch and (i<8 or i%5==0 or i>F-12):print(i,len(cur),sorted(cur)[:8])
    return L,cost,sorted(cur)
if __name__=='__main__':
    for R,h in [(11,3),(13,1),(9,1),(7,1)]:
        for M in [2,6,12]:
            alive=[]
            for E in range(max(R,h+1),max(R+1,200)):
                i,c,y=reverse(R,h,E,M,max(3,h+1))
                if y:alive.append(E)
            print(R,h,M,len(alive),alive[:28],flush=True)
