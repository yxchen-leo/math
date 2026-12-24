"""Local tests for simultaneous replacement by independent ticket sets."""
from residual import *
from links import bits, independent
from functools import lru_cache

def choices(g,r=4,t=5,excess=100):
    n=len(g); all_=(1<<n)-1
    # Masks representing possible sets of bare neighbors in the remainder.
    order=[0]
    for a in range(n):
        order += [m|(1<<a) for m in order if not m&g[a]]
    pool=sorted(order, key=lambda x:-x.bit_count())
    assert pool[0].bit_count()<=r
    @lru_cache(None)
    def extension(mask):
        if not mask:
            return 0
        i=mask.bit_length()-1
        m=mask^(1<<i)
        return max(extension(m),1+extension(m & ~g[i]))
    ready=[m for m in pool if extension(all_^m)<=r]
    lower=2*n-t if t==r+1 else 0
    total=min((r+1)*n-sum(map(int.bit_count,g)),n+excess,t*r)
    if total<lower:
        return
    cap=[r+1-row.bit_count() for row in g]
    # Each choice of i independent replacements must leave at most
    # r+1-i independent vertices among the unattacked vertices of J.
    def search(A,start,tot,bags):
        if len(A)==t:
            yield A
            return
        for j in range(start,len(ready)):
            u=ready[j]; a=u.bit_count()
            if tot+(t-len(A))*a<lower:
                break
            if tot+a>total or min((cap[i] for i in bits(u)),default=1)<=0:
                continue
            add=[(m|u,k+1) for m,k in bags]
            if any(extension(all_^m)+k>r+1 for m,k in reversed(add)):
                continue
            for i in bits(u):cap[i]-=1
            yield from search(A+(u,),j,tot+a,bags+add)
            for i in bits(u):cap[i]+=1
    yield from search((),0,0,[(0,0)])

def summary(n,r,t,amount,ex):
    for idx,g in enumerate(gen(n,r)):
        e=sum(map(int.bit_count,g))//2
        if e>amount:continue
        z=Counter()
        for W in choices(g,r,t,ex):
            row=[sum((x>>j)&1 for x in W) for j in range(n)]
            z[(sum(row),sum(max(0,x-1) for x in row))]+=1
        print('r,m,t idx edges count',r,n,t,idx,e,sum(z.values()),'dist',sorted(z.items())[:12],flush=True)
if __name__=='__main__':
    summary(*map(int,sys.argv[1:]))

