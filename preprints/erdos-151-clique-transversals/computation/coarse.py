from cleanrestore import *
@lru_cache(None)
def multi(k,lb):
    if lb==1:return trivial(k)
    return tuple(sum(1<<i for i in b) for b in combinations(range(1<<k),lb))

def simple(g,w,x,T):
    c=g[x].bit_count()
    k=T.bit_count()
    size=7+w[x]-(c-k)
    if w[x]==0 and not T and c>4:return ()
    if w[x]==1 and c>5:return ()
    if size==6 and k==2 and w[x]:
        return (1,8,6) if special else trivial(k)
    if size<5:return (9,) if k==2 and c-k-w[x]==3 and higher else multi(k,min(1<<k,2))
    if k>=2 and size-k<=4:
        if special and size-k<=3 and k==2 and size==5: return (9,7,14)
        if special and size-k<=3 and k==2: return (1,8,6)
        return multi(k,2) if size<=6 else trivial(k)
    return trivial(k)

if __name__=='__main__':
    restore.pack=simple
    special=False
    higher=False
    scan(9,prefilter=True)

