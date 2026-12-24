from room11 import *
from verify68pay import two,phi
def options(g,distinct=False):
    n=len(g);all=(1<<n)-1
    f=phi(g);d=degree(g)
    for M in range(1<<n):
        if not M or any(M&g[j] for j in bits(M)):continue
        k=M.bit_count()
        rank=sum(d[i]-2 for i in bits(M))
        Z=all^M
        T=Z
        while T:
            if distinct and T.bit_count()<k:
                T=(T-1)&Z;continue
            if allf(T,g,M):
                yield f[T],M,T
            T=(T-1)&Z
def allf(T,g,M):return all(g[i]&T for i in bits(M))
def survey(n,t,D=False):
    from collections import defaultdict
    S=defaultdict(dict);cases=Counter()
    for j,g in enumerate(y for y in readlinks(n) if t<0 or sum(degree(y))==t):
        if n==9 and sum(degree(g))>28:continue
        d=degree(g)
        for z,M,T in options(g,D):
            q=tuple(sorted(d[i]for i in bits(M)))
            x=sum(min(2,h-2)for h in q)
            k=M.bit_count()
            if z>=x+k/2+1:continue
            c=S[q]
            if z not in c:c[z]=(j,g,M,T)
            cases[q,z]+=1
    for q,c in sorted(S.items()):
        z=min(c);j,g,M,T=c[z]
        print(''.join(map(str,q)),z,'rank',sum(min(2,h-2)for h in q),'case',j,M,T,T.bit_count(),flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:survey(*map(int,s.split(',')))
