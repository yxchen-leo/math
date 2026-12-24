from paystar import *
import pycosat
from time import monotonic
from math import prod
import sys
def strategies(g,profile,allseeds=False):
    V=universe(g)
    sets=range(1,V+1) if allseeds else roots(g)
    maxpayments=[maximal(p[1])for p in profile]
    for I in sets:
        src=tuple(bits(I));rest=V^I
        if any(not max(maxpayments[x])for x in src):continue
        for choice in product(*(maxpayments[x]for x in src)):
            pay=[0]*len(g)
            for x,M in zip(src,choice):
                for a in bits(M):pay[a]|=1<<x
            if allseeds and any((g[x]&I)&~(M|pay[x]) for x,M in zip(src,choice)):continue
            D=0;normal=[]
            while True:
                old=D
                for y in bits(rest&~D):
                    m=pay[y]|(D&g[y])
                    if m not in profile[y][0]:
                        D|=1<<y;normal.append((y,m))
                if old==D:break
            if D==rest:
                # omit payments which are not needed at their destination
                raw=tuple((y,m)for y,m in normal)
                for x,M in zip(src,choice):
                    for y in bits(M):
                        if I>>y&1:
                            if x<y and pay[x]>>y&1:
                                pay[y]^=1<<x
                            continue
                        for i,(z,m) in enumerate(normal):
                            if z==y and m&~(1<<x) not in profile[y][0]:
                                normal[i]=(z,m&~(1<<x))
                                pay[y]^=1<<x
                yield tuple((x,sum(1<<i for i,a in enumerate(pay) if a>>x&1)) for x in src),tuple(normal)

class Reject:
    def __init__(self,g,options):
        self.g=g
        self.C=tuple(tuple(t)for t in options)
        self.ids=[]
        self.clauses=[]
        index=0
        for x,T in enumerate(self.C):
            L=list(range(index+1,index+1+len(T)))
            index+=len(T)
            self.ids.append(L)
            self.clauses.append(L)
            for i,j in combinations(L,2):self.clauses.append([-i,-j])
        self.index=index
        self.masks=[]
        for x,T in enumerate(self.C):
            src={m:tuple(j for j,(_,J) in zip(self.ids[x],T) if m not in J) for m in masks(g[x])}
            dst={m:tuple(j for j,(B,_) in zip(self.ids[x],T) if m in B)for m in masks(g[x])}
            self.masks.append((src,dst))
    def solve(self,maxit=10000,allseeds=False,add=None,limit=12):
        t=monotonic()
        seen=set()
        for i in range(maxit):
            z=pycosat.solve(self.clauses)
            if z=='UNSAT':
                return True,i,len(seen),round(monotonic()-t,3)
            active=set(j for j in z if j>0)
            indices=tuple(next(k for k,j in enumerate(L) if j in active) for L in self.ids)
            profile=tuple(self.C[x][a]for x,a in enumerate(indices))
            if add and add(self,indices):continue
            j=0
            for full in ([False,True] if allseeds else [False]):
                for plan in strategies(self.g,profile,full):
                    bad=tuple(sorted(a for kind,L in enumerate(plan)for x,m in L for a in self.masks[x][kind][m]))
                    if bad in seen:continue
                    assert not active.intersection(bad)
                    if not bad:return True,i+1,len(seen)+1,round(monotonic()-t,3)
                    j+=1;self.clauses.append(list(bad));seen.add(bad)
                    if j>=limit:break
                if j:break
            if not j:
                self.witness=indices
                return False,i,len(seen),round(monotonic()-t,3)
        return None,maxit,len(seen),round(monotonic()-t,3)
def scan(A,full=True):
    L=all_links()
    for a in A:
        g=L[a]
        R=Reject(g,[typed(len(g),x)for x in g])
        P=R.solve(2000,allseeds=full)
        print(a,sum(degree(g)),P,getattr(R,'witness',()),flush=True)
if __name__=='__main__':scan(list(map(int,sys.argv[1:]))or [6,66,67,63,840,870,900,916,931])
