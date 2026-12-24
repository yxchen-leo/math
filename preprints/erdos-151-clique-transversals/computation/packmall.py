from restore import *

@lru_cache(None)
def generic(n,k):
    out=[]
    for g in graphs(n):
        for t in combinations(range(n),k):
            if not independent(g,sum(1<<i for i in t)):continue
            ps=place(g,t,(1<<n)-1)
            for p in ps:
                for order in permutations(range(k)):
                    b=0
                    for m in bits(p):
                        b |= 1<<sum((m>>i&1)<<j for j,i in enumerate(order))
                    out.append(b)
    return antichain(out)

if __name__=='__main__':
    for n in range(4,7):
        for k in range(1,5):
            vals=generic(n,k)
            print('n/k',n,k,len(vals),vals[:15])

