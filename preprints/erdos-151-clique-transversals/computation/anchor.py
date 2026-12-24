from study10 import *
from links import independent
from collections import Counter
def defects(g,P):
    # assign either side colors. Returns tuple of defects ordered by endpoints
    A=tuple((i,j)for i,j in edges(g)if (P>>i&1)==(P>>j&1))
    return A
def free(n):return (1<<n)-1
@cache
def cuts(g):
    D=[]
    for P in range(1<<len(g)-1):
        F=defects(g,P)
        M=sum(1<<x for x in [])
        d=tuple(sum(x in z for z in F) for x in range(len(g)))
        if any(2*a>b.bit_count() for a,b in zip(d,g)):continue
        w=sum(1<<j for j,u in enumerate(d) if u)
        a=sum(1<<j for j,u in enumerate(d) if u>=2)
        only=not(w&P)or not(w&~P)
        if len(F)<=6:D.append((F,w,a,only,P))
    return D
def test():
    L=all_links()
    S=defaultdict(Counter)
    for a,g in enumerate(L):
        C=cuts(g)
        V=universe(g)
        T=sum(map(int.bit_count,g))
        h=min((len(A)for A,*_ in C),default=20)
        m=min((len(A)for A,z,w,*_ in C if not w),default=20)
        d=min((len(A)for A,z,w,s,_ in C if s),default=20)
        # can we avoid any vertex? any clique? any 2? etc
        b=min((M.bit_count()for M in range(1,V+1)if all(M&y for F,y,z,s,P in C)),default=20)
        v=all(any(not m&y for F,y,z,s,P in C) for x,r in enumerate(g)for i in bits(r)for m in [(1<<i)|(1<<x)])
        if a in (3,6,66,67,900,916,931):print(a,len(C),h,m,d,b,v,flush=True)
        S[len(g),T][h,m,d,b,v]+=1
    for i,t in sorted(S.items()):print(i,t.most_common(10),flush=True)
if __name__=='__main__':test()
