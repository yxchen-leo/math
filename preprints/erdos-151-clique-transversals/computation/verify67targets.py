from verify68marked import *
def count(n,k):
    # Each endpoint of a conflicting pair lying in a row triangle is special.
    # Ordinary rows occupy the low positions. We use all constructed labels,
    # with no deduplication by the underlying, unmarked graph.
    start=monotonic()
    D=Counter()
    goal=387+k
    for p in small_graphs(n-k,4):
        A=[x for x in arms(p,4) if 0<x.bit_count()<=3]
        if not A:continue
        for K,U in net(k):
            for G,d in make(4,n,k,p,A,K,U):
                D['all']+=1
                if cut(4,G,d)<goal:continue
                D['coarse']+=1
                c=costs(G,4,rows=d)
                if 274+4*n+cap(4,c,4*n-sum(d))[0]<goal:continue
                D['tight']+=1
                if maximal(G,4,goal-337-4*n,c,d):
                    D['left']+=1
                    assert (n,k)==(9,3) and sum(d)>=20 and c[4]>=4
    print('labels',n,k,sorted(D.items()),round(monotonic()-start,2),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions are required')
    for k in list(map(int,sys.argv[1:])) or [2,3,4,5]:
        for n in range(9,15):count(n,k)
