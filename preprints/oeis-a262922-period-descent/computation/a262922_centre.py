"""Small rational windows. Screen of the backward (negative) part.
Works with over-approximations only. A surviving word need not be realizable.
K = ceil(k*m/q)-R, c = q*(K+R)-k*m, r = K-j, u = k*N_j-q*x_j.
"""
from math import gcd
from functools import lru_cache

def gc(g, M, j, y):
    # g|j, gcd(x/g,j/g)=1, y=x/g mod M.
    h=gcd(M,g)
    return (j%h==0 and gcd(y,gcd(j//h,M//h))==1)

def neg(m,R,q,k,M,L,trace=False,full=True):
    # m considered modulo q*M. k coprime to q.
    C=(k*m+q-1)//q
    c=q*C-k*m; K=C-R
    iM=range(M)
    # impose local primitivity gcd(N_j,m)=1, N=(u+q*x)/k
    h=gcd(m,M) if full else 1
    def ok(u,x):return gcd((u+q*x)//gcd(k,M),h//gcd(k,h))==1 and (u+q*x)%gcd(k,M)==0
    s={(u,x) for u in range(1,42*q-6*c) for x in iM if ok(u,x)}
    for r in range(1,L+1):
        if not s: return r-1,0
        t=set()
        j=K-r
        z=gcd(j,M)
        delta=r*q-c
        top=6*delta+42*q
        for u,x in s:
            if u>delta:
                a=u-delta
                b=(x-C+r)%M
                if gcd(b,z)==1 and ok(a,b): t.add((a,b))
            for g in range(2,(top-1)//u+1):
                if gcd(g,h)>1 or not gc(g,M,j,x):continue
                a=u*g; b=x*g%M
                if ok(a,b):t.add((a,b))
        s=t
        if trace and (r<=10 or r%10==0):print(r,len(s),sorted(s)[:5],flush=True)
    return L,len(s)
if __name__=='__main__':
    from sys import argv
    m,R,q,k,M,L=map(int,argv[1:])
    print(neg(m,R,q,k,M,L,True))

@lru_cache(None)
def divs(n):
    return tuple(g for i in range(1,int(n**.5)+1) if n%i==0 for g in set((i,n//i)) if g>1)

def pos(m,R,q,k,M,L,trace=False,full=True):
    C=(k*m+q-1)//q
    c=q*C-k*m; K=C-R
    iM=range(M)
    h=gcd(m,M) if full else 1
    @lru_cache(None)
    def ok(u,x):return gcd((q*x-u)//gcd(k,M),h//gcd(k,h))==1 and (q*x-u)%gcd(k,M)==0
    @lru_cache(None)
    def opts(j,g,x):
        return [v for v in range(M) if g*v%M==x and gc(g,M,j,v)]
    s={(-u,x) for u in range(1,42*q-6*c) for x in iM if ok(-u,x)}
    for r in range(L):
        if not s: return r,0
        t=set()
        j=K+r
        z=gcd(j,M)
        delta=r*q+c
        for u,x in s:
            if gcd(x,z)==1:
                a=u+delta; b=(x+C+r)%M
                if ok(a,b):t.add((a,b))
            # At u=0 keep all residue classes for the divisor; no cutoff.
            for g in (divs(abs(u)) if u else range(2,2+M)):
                if gcd(g,h)>1:continue
                a=u//g
                for b in opts(j%M,g%M,x):
                    if ok(a,b):t.add((a,b))
        s=t
        if trace and (r<=10 or r%10==0):print(r,len(s),sorted(s)[:5],flush=True)
    return L,len(s)
