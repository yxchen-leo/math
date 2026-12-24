from study10 import *
def perms(n):
    R=[]
    for p in permutations(range(1,n)):
        if p[0]<p[-1]:R.append((0,)+p)
    return R
def proper(g,c=5):
    n=len(g)
    order=sorted(range(n),key=lambda i:-g[i].bit_count())
    N=[list(bits(x))for x in g]
    u=[-1]*n
    def go(k,h):
        if k==n:yield tuple(u);return
        j=order[k];O={u[y] for y in N[j]}
        for t in range(min(h+1,c)):
            if t not in O:
                u[j]=t
                yield from go(k+1,max(h,t+1))
                u[j]=-1
    return go(0,0)
def maps(g,mode=0):
    C=Counter()
    B=blockers(g)
    A=edges(g)
    p=perms(5)
    P=p[:len(p)]
    for col in proper(g):
        b=0
        for k,perm in enumerate(P):
            a=[perm[x] for x in col]
            m=sum((abs(a[x]-a[y])in(1,4))<<j for j,(x,y) in enumerate(A))
            if B>>m&1:b|=1<<k
        C[b]+=1
    return C
if __name__=='__main__':
    L=all_links()
    for a in [*range(7),*range(52,68),900,916,931]:
        g=L[a]
        T=maps(g)
        print(a,len(g),sum(degree(g)),sum(T.values()),sum(T.values())-T[0],Counter(t.bit_count() for t in T),flush=True)
