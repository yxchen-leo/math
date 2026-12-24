from restore import *
import restore

@lru_cache(None)
def anylow(c,k):
    out=[]
    for g in G8:
        for i in range(len(g)):
            if g[i].bit_count()!=c:continue
            for t in permutations(bits(g[i]),k):
                left=255^(1<<i)^(g[i]^sum(1<<j for j in t))
                out.extend(place(g,t,left))
    return antichain(out)
@lru_cache(None)
def trivial(k):
    return tuple(1<<i for i in range(1<<k))

def pack2(g,w,x,T):
    c=g[x].bit_count()
    k=T.bit_count()
    if w[x]:
        if w[x]==1 and usehigh:return all_high(c,k)
        return trivial(k)
    return anylow(c,k)

def scan(n,cut=3,exact=False,prefilter=True):
    for a,g in enumerate(classes(n)):
        if n==9 and sum(map(int.bit_count,g))!=28:continue
        for t in range(cut+1):
            if exact and t!=cut:continue
            ws=[w for w in budgets(n,t) if (not prefilter or valid(g,w)) and check(g,w)]
            if ws or t==cut:
                print(n,a,t,len(ws),ws[:1],flush=True)
                break

if __name__=='__main__':
    for c in range(2,5):
        for k in range(c+1):
            print('low',c,k,anylow(c,k))
    for usehigh in [False,True]:
        restore.pack=pack2
        print('usehigh',usehigh)
        scan(9)
        scan(8)

