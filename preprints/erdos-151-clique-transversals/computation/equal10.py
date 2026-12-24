from anchor import *
from links import bad
from functools import cache
from itertools import product
@cache
def Q(g,k=3):
    M=[0]*(1<<len(g))
    p=[k]*len(g)
    F=universe(g)
    for s in range(1,F+1):
        i=s.bit_length()-1
        u=s^(1<<i)
        M[s]=v=M[u]+3-2*(g[i]&u).bit_count()
        assert v>=0
        if v>=k or s.bit_count()==1:continue
        for j in bits(F^s):p[j]=min(p[j],v)
    return tuple(p)
def cover(B):
    return sum(1<<i for i in set(k for e in B for k in e))
@cache
def broken(g):
    Z=[]
    for B,*_ in cuts(g):
        cond=[]
        for i in range(1,len(B)+1):
            for D in combinations(B,i):
                E=cover(D)
                if sum(g[j].bit_count()!=2 for j in bits(E))>6*(i-1):continue
                cond.append((E,6*(i-1)))
        if not cond:return []
        Z.append(tuple(cond))
    return Z
def failures(g,R):
    return all(any(sum(R[j]for j in bits(M))<=t for M,t in D)for D in broken(g)) and bool(broken(g))
def solve(g,hi=3,limit=12):
    l=degree(g)
    M=[0 if j==2 else 1 for j in l]
    Q0=[1 if j==2 else 3 if j==3 else hi for j in l]
    C=broken(g)
    opt=[]
    def go(r,J):
        if J>limit or any(all(j<=v for j,v in zip(r,w))for w in opt):return
        for cuts1 in C:
            if any(sum(r[x] for x in bits(S))<=p for S,p in cuts1):continue
            A=set()
            for S,p in cuts1:
                A|={x for x in bits(S) if r[x]>M[x]}
            for x in sorted(A):
                r[x]-=1;go(r,J+int(l[x]>=3));r[x]+=1
            return
        opt[:]=[w for w in opt if any(j<v for j,v in zip(r,w))]
        opt.append(tuple(r))
    seen=set()
    prev=go
    def go(r,J):
        t=tuple(r)
        if t in seen:return
        seen.add(t);prev(r,J)
    if C:go(Q0,0)
    return opt
def dl(g,r):return sum(3-u for d,u in zip(degree(g),r)if d>=3)
def run():
    L=all_links()
    groups=Counter()
    N=0
    A=[]
    for a,g in enumerate(L):
        n=len(g)
        if sum(degree(g))!=3*n:continue
        q=Q(g)
        h=dl(g,q)
        R=solve(g)
        v=min([dl(g,r)for r in R]or[30])
        groups[h,v]+=1
        if h>=v:
            N+=1
            if N<=10:print(a,degree(g),q,h,v,min(R,key=lambda r:dl(g,r)),len(R),flush=True)
        A.append([a,q,R])
    print(N,groups,flush=True)
    json.dump(A,open('equal10.json','w'))
if __name__=='__main__':run()
