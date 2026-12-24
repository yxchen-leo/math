"""Small residual tests for exchange with unused capacity at most three."""
from links import *

def max3(g):
    """The induced graph has no 4-clique and no free 4-set."""
    for i in range(len(g)):
        if g[i].bit_count() > 3:
            return False
        for j in bits(g[i]):
            u = g[i] & g[j]
            if not independent(g, u):
                return False
    for vs in combinations(range(len(g)), 4):
        h = sum(1 << i for i in vs)
        if not any(((g[i] & g[j]) == 0 or (g[i] & g[j] & h))
                   for i,j in combinations(vs,2) if (g[i]>>j)&1):
            return False
    return True

def small(n):
    if n==1:
        yield (0,)
        return
    ans=set()
    for g in small(n-1):
        for m in range(1 << (n-1)):
            if m.bit_count()>3 or any(g[i].bit_count()==3 for i in bits(m)):continue
            h=tuple(x | (((m>>i)&1) << (n-1)) for i,x in enumerate(g))+(m,)
            h=canonical(h)
            if h not in ans:
                ans.add(h)
                yield h

def fits(g,s=4):
    pool=[i for i in range(1<<len(g)) if independent(g, i)]
    @lru_cache(None)
    def allow(M):
        return max(i.bit_count() for i in pool if not i&M)
    def rec(X,lo):
        if len(X)==s:
            yield X
            return
        for j in range(lo,len(pool)):
            y=pool[j]
            for J in range(1<<len(X)):
                u=y
                for a in bits(J): u|=X[a]
                if allow(u)+J.bit_count()+1>4:break
            else:
                yield from rec(X+(y,),j)
    return rec((),0)

def show(n):
    for g in small(n):
        if not max3(g):continue
        degrees=[d.bit_count() for d in g]
        print(n,g,'e',sum(degrees)//2,'tri',sum((g[i]&g[j]).bit_count()
            for i in range(n) for j in bits(g[i]))//6,flush=True)
        for k in [2,3,4]:
            cnt=Counter(tuple(sorted(x.bit_count() for x in X)) for X in fits(g,k))
            print('  ',k,'min',min((sum(c),c) for c in cnt) if cnt else '-',len(cnt),
                  'types',list(cnt) if k==4 else '')
if __name__=='__main__':
    for n in sys.argv[1:] or ['7','8']: show(int(n))

