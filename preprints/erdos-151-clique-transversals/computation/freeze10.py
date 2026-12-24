from study10 import *
from sponsor import packets,minimal,project
@cache
def compulsory(g):
    # edges whose deletion eliminates every possible blocker
    B=blockers(g)
    return tuple((x,y) for k,(x,y) in enumerate(edges(g)) if not (B&(B>>(1<<k))&~ones(len(edges(g)),k)))
@cache
def peel(g,K):
    B=blockers(g)
    for i in bits(K):B&=(B>>(1<<i))&~ones(len(edges(g)),i)
    return not B
@cache
def small_cuts(g,k=2):
    M=1<<len(edges(g))
    cuts=[]
    for p in range(1,k+1):
        for S in combinations(range(len(edges(g))),p):
            W=sum(1<<j for j in S)
            if any(W&x==x for x in cuts):continue
            if peel(g,W):cuts.append(W)
        if cuts:break
    return cuts
def log():
    L=all_links()
    C=defaultdict(Counter)
    for a,g in enumerate(L):
        m=compulsory(g)
        C[len(g),sum(degree(g))][len(m)]+=1
        if a in [0,3,6,63,66,67,870,900,916,931]:print(a,m,len(small_cuts(g)),flush=True)
    for k,v in sorted(C.items()):print(k,v)
if __name__=='__main__':log()
