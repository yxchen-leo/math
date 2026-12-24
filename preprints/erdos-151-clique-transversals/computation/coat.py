from freeze10 import *
from functools import lru_cache
from itertools import product
from links import canonical
@cache
def project_packets(h,M):
    K=packets(h)
    m=[sum(((t>>i)&1)<<p for p,i in enumerate(bits(M)))for t in range(1<<len(h))]
    return minimal(frozenset(sum(1<<i for i in set(m[k] for k in bits(q)))for q in K if q))
@cache
def step(h,i,j,skip):
    # i=v and j=y in h=L_x, skip t in N(v) already removed
    R=tuple(bits(universe(h)&~((1<<i)|(1<<j)|skip)))
    m=sum((h[j]>>u&1)<<p for p,u in enumerate(R))
    return project_packets(restrict(h,R),m)
@cache
def fstep(h,i,j):
    H,inc=project(h,i)
    m=inc[list(bits(h[i])).index(j)]
    return project_packets(H,m)
@cache
def permute(K,p):
    # reorder old contacts by p
    return frozenset(sum(1<<sum(((m>>i)&1)<<j for j,i in enumerate(p))for m in bits(z)) for z in K)
@cache
def comp(K,d):
    return frozenset(sum(1<<(((1<<d)-1)^m) for m in bits(z)) for z in K)
@cache
def classes(K,d):
    return tuple({permute(K,p) for p in permutations(range(d))})
@cache
def allperm(K,d):
    return minimal(frozenset(x for C in classes(K,d) for x in C))
@cache
def compatible(K,L,d):
    return any(not x&y for x in K for y in allperm(L,d))
def data(limit=10):
    L=all_links(limit)
    S=defaultdict(Counter)
    for a,h in enumerate(L):
        H=Counter()
        for i,r in enumerate(h):
            J=hard(h,i)
            for j in bits(r):
                d=h[j].bit_count()-1
                K=fstep(h,i,j)
                A=allperm(K,d)
                H[d+1,A]+=1
                S[d+1,A][(len(h),r.bit_count(),J)]+=1
    P=defaultdict(list)
    for (d,K),D in S.items():P[d].append((K,D))
    for d,Q in sorted(P.items()):
        print('c',d,len(Q),flush=True)
        for u,(k,t)in enumerate(Q):
            f=[v for v,(a,_)in enumerate(Q)if compatible(k,a,d-1)]
            print(u, [tuple(bits(z))for z in sorted(k)[:5]],f, sum(t.values()),sorted(set((i,j)for i,j,b in t))[:8],flush=True)
    return S
if __name__=='__main__':data()
