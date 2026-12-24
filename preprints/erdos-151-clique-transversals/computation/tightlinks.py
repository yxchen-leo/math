from stars import *
@lru_cache(None)
def code(g):
    n=len(g)
    c=[10]*n
    for m in range(1,1<<n):
        val=3*m.bit_count()-sum((g[i]&m).bit_count() for i in bits(m))
        for i in bits((1<<n)-1-m):
            c[i]=min(val,c[i])
    return tuple(c)
def high(g):
    for H in range(1<<len(g)):
        if H.bit_count()>3:continue
        def good(i):
            if H>>i&1:return True
            d=g[i].bit_count()
            if d==2:return g[i]&~H==0
            if d==3:return True
            if d==4:return sum(g[j].bit_count()==4 or (H>>j&1) for j in bits(g[i]))>=2
            return False
        if all(good(i) for i in range(len(g))):yield H

if __name__=='__main__':
 for m in [0,1,2,3]:
    cnt=Counter()
    for a,g in enumerate(classes(10)):
        if sum(map(int.bit_count,g))!=30:continue
        for H in high(g):
            if H.bit_count()!=m:continue
            c=code(g)
            cnt[tuple(sorted(set((g[i].bit_count(),c[i]) for i in range(10) if not H>>i&1 and c[i]<3)))]+=1
    print(m,cnt,flush=True)
