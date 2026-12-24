"""Exploratory necessary conditions for degree profiles."""
from study10 import *
from itertools import combinations
from collections import defaultdict
from functools import lru_cache
@cache
def identical(a,n,c):
    return a==n and a==c+4 and a in (8,9,10)
@cache
def abstract(t,rule):
    y,z,b,S=rule
    return (y,z,b,S)
@cache
def actions(g,x):
    adj=list(bits(g[x]))
    def comp(u):return sum((u>>w&1)<<k for k,w in enumerate(adj))
    return tuple((W,adj.index(y),-1 if z<0 else adj.index(z),b) for W,y,z,b in relations(g,x))
@cache
def lowchoices(n,c,hardbit):
    result=[]
    for h in readlinks(8)+readlinks(9):
        if identical(len(h),n,c):continue
        for i,u in enumerate(h):
            if u.bit_count()!=c or hard(h,i)!=hardbit:continue
            for p in permutations(bits(u)):
                result.append((h,i,p))
    return tuple(result)
@cache
def test(h,i,p,y,z,c,S):
    D=(1<<i)|sum(1<<p[k] for k in bits(S))
    return possible_color(h,p[y],-1 if z<0 else p[z],c,D)
@cache
def options(n,c,b,checks):
    R=set()
    for h,i,p in lowchoices(n,c,b):
        if all(test(h,i,p,*r) for r in checks):
            R.add((len(h),tuple(h[t].bit_count()for t in p)))
    return tuple(R)
@cache
def compression(r):
    return {m:sum((m>>w&1)<<k for k,w in enumerate(bits(r))) for m in range(1<<r.bit_length()) if not m&~r}
def build(g,H,high=0,excess=0):
    n=len(g)
    allmask=universe(g)
    @cache
    def gone(W):
        d=allmask&~(H|W)
        while True:
            old=d
            for i in bits(allmask&~(d|W)):
                if (g[i]&d).bit_count()>(0 if not high>>i&1 else 1 if not excess>>i&1 else 99):
                    d|=1<<i
            if d==old:return d
    V=[]
    for x,u in enumerate(g):
        checks=tuple((y,z,b,compression(u)[gone(W)&u]) for W,y,z,b in actions(g,x))
        V.append(options(n,u.bit_count(),(H>>x)&1,checks))
    return V
@cache
def degreevec(g,H):
    L=build(g,H,universe(g),universe(g))
    return tuple(min([h for h,r in t]+[10])for t in L)
def study():
    L=all_links()
    counts=defaultdict(Counter)
    st=monotonic()
    for a,g in enumerate(L):
        n=len(g);t=sum(degree(g))
        if t<3*n-2:continue
        if n>=10 and (t>=36 or not a%15==0):continue
        B=sum(hard(g,x)for x in range(n))
        D=Counter()
        for H in range(1<<len(g)):
            d=degreevec(g,H)
            k=sum(d)-8*n
            high=d.count(10)
            if n>=10 and k+t>42:continue
            if n==9 and k+t>39:continue
            D[(k,H.bit_count(),high)]+=1
        print(a,n,t,'B',B,'num',sum(D.values()),min(D or [None]),min((x[0]-x[1] for x in D),default=None),min((x[0]+x[1]-B for x in D),default=None),round(monotonic()-st,1),flush=True)
if __name__=='__main__':study()
