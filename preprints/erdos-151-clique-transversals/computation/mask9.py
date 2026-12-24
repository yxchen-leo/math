from arc9ext import *
import sys
@cache
def choice(active,t,hard=0):
    return traits([r for k,r in profiles(active,t) if int(0 in r[-1])==hard])
def prep(active):
    return {(t,j):choice(active,t,j) for t in (2,3,4) for j in (0,1)}
def get(g,H,T):
    D=[T[u.bit_count(),(H>>i)&1] for i,u in enumerate(g)]
    if not all(D):return None
    return relax(g,D)
def trial(k):
    first=monotonic()
    T=prep(tuple(ALL))
    print('prepared',round(monotonic()-first),flush=True)
    for j,g in enumerate(ALL):
        n=len(g)
        good=[]
        for a in combinations(range(n),k):
            m=sum(1<<i for i in a)
            z=get(g,m,T)
            if z:good.append((m,z[0].bit_count()))
        print(j,sum(map(int.bit_count,g)),len(good),good[:2],round(monotonic()-first,1),flush=True)
if __name__=='__main__':trial(int(sys.argv[1]))
