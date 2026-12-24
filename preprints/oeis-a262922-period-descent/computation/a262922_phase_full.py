"""Candidate projections at K=0 (odd primes) and K=b (at 2).
For b < 0 odd and R even, -b <= R-8, use PhaseGrowth.no_loss.
Else this is heuristic only. Screen after projecting the slope. q is denominator of eta, a power of two.
For now this models ordinary steps, not the end of an excursion.
"""
from math import gcd
from a262922_phase import v2

def advance(R,b,i,y,q,u):
    n=min(30,v2(b+i))
    g=gcd(i,y)
    if g:g>>=v2(g)
    if n==0 or u:
        if g==1:yield y+(R+i)*q,q,(u+b+i+R)%2,1
        else:yield y//g,q,u,g
    if n>0 and not u:
        for h in range(1,min(n, v2(y)+bound(b,i+1).bit_length()-q.bit_length())+1):
            m=1<<min(h,v2(y))
            assert q==1 or m==1
            for o in ((0,1) if h==n else (1,)):
                yield y//(m*g),(q<<h)//m,o,g<<h

def bound(b,i):
    # Q_i <= w if i+1<=w, b+2<=w and 4<=w
    if b<0 and b%2:return 1<<max(0,i.bit_length()-2)
    if b<0: return (1<<(max(i,3).bit_length()-1))>>v2(b)
    return (1<<max(i,b+1,3).bit_length())>>v2(b)

def seeds(R,b,sharp=False):
    w=bound(b,1)
    X=(1,-1) if not sharp else (1,)
    S={(R*a+z,a,p) for a in [1<<k for k in range(w.bit_length())] for z in X for p in [0,1]}
    S|={(z,a,p) for a in [1<<k for k in range(w.bit_length())] for z in X for p in [0,1]}
    S|={(f+z*(1<<k),1,p) for k in range((6*R+15).bit_length()) for z in X for p in [0,1] for f in [0,R]}
    return {v for v in S if v[0] and (not sharp or v[0]>0)}

def run(R,b,L,S=None,trace=False,sharp=False):
    if S is None:S=seeds(R,b,sharp)
    hi=len(S);count=0;N=0
    resets=[]
    for i in range(1,L+1):
        if not S:return i-1,hi,count,len(S),resets
        count+=len(S);hi=max(hi,len(S))
        if trace and (i<15 or i%20==0):print(i,len(S),list(S)[:4])
        T=set()
        for y,q,u in S:
            if y>0 and y*(1<<(R-7)) < 6*q*i and ((b+i)*y-q*i*u)%(2*q)==0:
                resets.append((i,y,q))
            for z,d,p,g in advance(R,b,i,y,q,u):
                if d<=bound(b,i+1):T.add((z,d,p))
                if not z: N+=1
        S=T
    return L,hi,count,len(S),resets
if __name__=='__main__':
    from sys import argv
    low,high,L,J=map(int,argv[1:5])
    for R in range(low,high+1):
        out=[]
        for b in range(1+R%2,J,2):
            d,n,c,rest,resets=run(R,b,L,sharp=True)
            out.append((bool(resets),d,b,len(resets),n,c,rest))
        print(R,min(out),sum(d==L for _,d,*_ in out),flush=True)
