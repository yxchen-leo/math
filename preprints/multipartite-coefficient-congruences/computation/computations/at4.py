"""Normalized balanced multipartite coefficient, exterior expansion for four vertices per class."""
from itertools import combinations
from functools import lru_cache
import sys,time
def kostka(t):
    a,b,c,d=[v-i for i,v in enumerate(t)]
    r=sum((a,b,c,d))//4; total=0
    for x in range(a,b+1):
        for y in range(b,c+1):
            z=3*r-x-y
            if not c<=z<=d:continue
            total+=max(0,min(y,2*r-y)-max(x,2*r-z)+1)
    return total

def tables(k):
    N=4*k
    rows=[[]for i in range(N)]
    for a,b,c in combinations(range(N),3):
        d=2*(N-1)-a-b-c
        if c<d<N:
            t=(a,b,c,d)
            m=sum(1<<x for x in t)
            inv=((1<<b)-(1<<a))^((1<<d)-(1<<c))
            rows[a].append((m,inv,kostka(t)))
    return rows
def coeff(k):
    rows=tables(k)
    @lru_cache(None)
    def visit(x):
        if not x:return 1
        a=(x&-x).bit_length()-1
        s=0
        for m,f,t in rows[a]:
            if m&x==m:
                y=t*visit(x^m)
                if (f&x).bit_count()%2:s-=y
                else:s+=y
        return s
    A=visit((1<<(4*k))-1)
    info=visit.cache_info()
    visit.cache_clear()
    return A,info.misses
if __name__=='__main__':
    for k in range(1,int(sys.argv[1])+1):
        t=time.monotonic()
        a,c=coeff(k)
        print(k,a,c,round(time.monotonic()-t,3),flush=True)
