from relay import *
from collections import Counter,defaultdict
from time import monotonic
@cache
def envelopes(inc,K):
    D=(1<<len(inc))-1
    arr=set()
    for w in bits(K):
        A=sum(1<<i for i,a in enumerate(inc)if not w&a)
        B=sum(1<<i for i,a in enumerate(inc)if w&a==a)
        arr.add(A|(B<<len(inc)))
    return maximal(frozenset(arr))
@cache
def scope(C,d):
    # An entry is a pair U0,U1 of places where all noncentral
    # contacts have a uniform spoke color. Downward closure.
    u=0
    for c in C:
        for m in submasks(c):u|=1<<m
    return u
@cache
def minima(g,i):
    H,inc=project(g,i)
    d=len(inc)
    patterns={scope(envelopes(inc,K),d) for K in packets(H) if K}
    return minimal(frozenset(patterns))
@cache
def moveW(d,Q,p):
    R=arrange(d,p)
    F=(1<<d)-1
    return sum(1<<(R[a&F]|(R[a>>d]<<d))for a in bits(Q))
@cache
def states(d,orders=(8,9),force=False):
    DAT=defaultdict(set)
    for m in orders:
        for g in readlinks(m):
            for i,x in enumerate(g):
                if x.bit_count()!=d:continue
                ordered=tuple(g[y].bit_count() for y in bits(x))
                for p in permutations(range(d)):
                    f=tuple(ordered[p.index(j)] for j in range(d))
                    k=(m,f)if force else None
                    for z in minima(g,i):
                        DAT[k].add(moveW(d,z,p))
    return {k:minimal(frozenset(X))for k,X in DAT.items()}
@cache
def zview(d,Q):
    return tuple((a&((1<<d)-1),a>>d) for a in maximal(frozenset(bits(Q))))
def show():
    for orders in ((8,),(8,9)):
        for d in range(2,max(orders)-3):
            c=states(d,orders).get(None,())
            print(d,orders,len(c),[zview(d,q)for q in c[:4]],flush=True)
            P=states(d,orders,True)
            print('special',len(P),sum(map(len,P.values())),max(map(len,P.values())),flush=True)
if __name__=='__main__':show()
