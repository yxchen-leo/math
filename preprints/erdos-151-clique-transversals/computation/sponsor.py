"""Try to assign responsibility for each edge of L_v to one endpoint.
For x in L_v, i=v in h=L_x, the external neighbors are B. For any
precoloring of h[B], find all subsets of D=N_h(i) for which we can
make v and the external neighbors of those positions have one spoke
color. Then xy can be given the other color to satisfy ALL triangles
containing xy, regardless of the choices at y.
"""
from study10 import *
from functools import lru_cache
from itertools import combinations
@cache
def maximal(S):
    return tuple(sorted(x for x in S if not any(x!=y and x&y==x for y in S)))
@cache
def minimal(S):
    return tuple(sorted(x for x in S if not any(x!=y and x&y==y for y in S)))
@cache
def project(h,i):
    T=tuple(bits(h[i]))
    B=tuple(bits(universe(h)&~(1<<i)&~h[i]))
    H=restrict(h,B)
    inc=tuple(sum((h[t]>>a&1)<<k for k,a in enumerate(B))for t in T)
    return H,inc
@cache
def packets(g):
    n=len(g);full=(1<<(1<<n))-1
    K={full}
    for x,y in edges(g):
        a,b=ones(n,x),ones(n,y)
        K={z for S in K for z in (S&~(a&b),S&(a|b))}
    return tuple(K)
@cache
def sponsor(H,inc):
    top=(1<<len(inc))-1
    good=[]
    for i in range(1<<len(H)):
        L=sum(1<<j for j,k in enumerate(inc) if not k&i)
        R=sum(1<<j for j,k in enumerate(inc) if k&i==k)
        good.append((L,R))
    down=[sum(1<<j for j in range(1+top) if not j&~m)for m in range(1+top)]
    families=set()
    for K in packets(H):
        if not K:continue
        s=0
        for m in bits(K):
            a,b=good[m]
            s|=down[a]|down[b]
        families.add(s)
    return minimal(frozenset(families))

def possible(g,x):
    return sponsor(*project(g,x))

def rates(g,i):
    ar=possible(g,i)
    k=g[i].bit_count()
    full=(1<<k)-1
    return min(sum((s>>(full^(1<<i)))&1 for i in range(k)) for s in ar)
def rank(g,i):
    ar=possible(g,i)
    k=g[i].bit_count()
    full=(1<<k)-1
    return min(max(z.bit_count()for z in bits(s))for s in ar)
def cases(g,i):
    return tuple(maximal(tuple(bits(s))) for s in possible(g,i))
def main():
    L=all_links()
    S=defaultdict(Counter)
    for a,g in enumerate(L):
        T=Counter()
        for i,r in enumerate(g):
            n=len(g);c=r.bit_count()
            p=rates(g,i);q=rank(g,i)
            b=hard(g,i)
            T[(c,p,q)]+=1
            S[n,c,b][p,q]+=1
        if n==8 or a in [66,63,67,840,900,870,150,916,931]:
            print(a,degree(g),sorted(T.items()),flush=True)
            if n==8:
                print(' ',sorted(set((r.bit_count(),cases(g,i))for i,r in enumerate(g))),flush=True)
    for key,v in sorted(S.items()):print(key,sorted(v.items()),flush=True)
if __name__=='__main__':main()
