"""Deletion propagation from an unprotected link vertex to the second layer."""
from nine67 import *
import sys
from itertools import product
@cache
def reach(g,v,omit):
    m=1<<v
    while True:
        t=m
        for i in bits(t):m|=g[i]&~omit
        if t==m:return m
@cache
def req(g):
    B=blocked(g)
    es=pairs(g)
    e=len(es)
    out=[set() for i in g]
    for j,(x,y) in enumerate(es):
        for k,(a,b) in enumerate(es):
            if k==j:continue
            M=col(e,j,0)^col(e,k,0)
            if M&B and B&~M:continue
            W=(1<<x)|(1<<y)|(1<<a)|(1<<b)
            if x not in (a,b):out[x].add((W,y))
            if y not in (a,b):out[y].add((W,x))
    return tuple(tuple(sorted(L)) for L in out)
@cache
def options9(t):
    return tuple((h,i,p) for h in ALL for i,r in enumerate(h)
                 if r.bit_count()==t for p in permutations(bits(r)))
@cache
def odd(h,r,S):
    assert not S>>r&1
    v=reach(h,r,S)
    color=[None]*len(h)
    color[r]=0
    q=[r]
    while q:
        i=q.pop()
        for j in bits(h[i]&v):
            if color[j] is None:
                color[j]=1-color[i]
                q.append(j)
            elif color[j]==color[i]:return True
    return False
@cache
def holds(h,i,p,y,W,D,unique):
    # coords W,D,unique already expressed relative to p
    removed=1<<i
    visiting=1<<i
    for z in bits(D):
        removed|=1<<p[z]
        if unique>>z&1:
            a=p[z]
            if h[a].bit_count()<4:removed|=h[a]&~h[i]
    fixed=sum(1<<p[z] for z in bits(W))
    while True:
        old=removed
        for a,w in enumerate(h):
            if not (removed|fixed)>>a&1 and (w&removed).bit_count()>=2:removed|=1<<a
        if old==removed:break
    return odd(h,p[y],removed)
def test(g,hard,x):
    T=list(bits(g[x]))
    def compress(M):
        return sum(((M>>i)&1)<<j for j,i in enumerate(T))
    for W,y in req(g)[x]:
        D=0
        for a in range(len(g)):
            if W>>a&1:continue
            C=reach(g,a,W)
            if C&~hard:D|=C
        single=sum(1<<a for a in T if (g[a]&W).bit_count()==1)
        yield T.index(y),compress(W),compress(D),compress(single)
@cache
def avail(n,t,hard=False):
    return tuple((h,i,p) for h,i,p in options9(t)
        if not(n==len(h)==8 and t==4) and touch(h,i)[0]==int(hard))
@cache
def cut(n,t,hard,checks):
    return tuple((h,i,p) for h,i,p in avail(n,t,hard) if all(holds(h,i,p,*c) for c in checks))
def cheap(g,H):
    return all(cut(len(g),d.bit_count(),(H>>x)&1,tuple(test(g,H,x))) for x,d in enumerate(g))
def first():
    start=monotonic()
    for j,g in enumerate(ALL):
        n=len(g)
        c=Counter(m.bit_count()for m in range(1<<n) if cheap(g,m))
        print(j,sum(map(int.bit_count,g)),sum(touch(g,i)[0] for i in range(n)),min(c or [99]),sum(c.values()),c[0],c[1],c[2],round(monotonic()-start,1),flush=True)
if __name__=='__main__':first()
