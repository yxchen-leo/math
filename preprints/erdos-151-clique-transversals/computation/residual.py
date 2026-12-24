"""Small remainders for the clique-transversal inequality.
Graphs use bit sets for adjacency rows.  The free-number test always
uses maximality in the current induced subgraph (necessary condition).
"""
import sys,json
from collections import Counter
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from links import canonical, independent, bits

def valid(g,r):
    n=len(g)
    if min(row.bit_count() for row in g) < n - 1 - [0,2,5,8,13,17][r-1]:
        return False
    if n<=r:
        return True
    # Only test sets containing the newly inserted vertex if the family
    # of permitted pairs stayed unchanged.
    bare=[sum(1<<j for j in bits(g[i]) if not g[i]&g[j]) for i in range(n)]
    def exists(chosen,avail,k):
        if k==1:
            return bool(avail)
        while avail.bit_count()>=k:
            i=avail.bit_length()-1
            avail^=1<<i
            no=bare[i]
            for j in bits(chosen&g[i]):
                no |= g[i]&g[j]
            if exists(chosen|(1<<i),avail & ~no,k-1):
                return True
        return False
    return not exists(0,(1<<n)-1,r+1)

def path(n,r):
    return Path('rest%d-%02d.json'%(r,n))

def gen(n,r):
    if n==1:
        return [(0,)]
    filename=path(n,r)
    if filename.exists():
        return [tuple(g) for g in json.loads(filename.read_text())]
    out=set()
    for g in gen(n-1,r):
        # Take the last vertex to have minimum degree.
        j=min(x.bit_count() for x in g)
        for d in range(max(n-1-[0,2,5,8,13,17][r-1],0),min(r,j+1)+1):
            short=sum(1<<i for i,x in enumerate(g) if x.bit_count()<d)
            if short.bit_count()>d:
                break
            can=[i for i,x in enumerate(g) if d<=x.bit_count()<r]
            for more in combinations(can,d-short.bit_count()):
                m=short+sum(1<<i for i in more)
                if any(not independent(g,g[i]&m) for i in bits(m)):
                    continue
                h=tuple(x | (((m>>i)&1) << (n-1)) for i,x in enumerate(g))+(m,)
                if not valid(h,r):
                    continue
                out.add(canonical(h))
    filename.write_text(json.dumps(sorted(out)))
    print('r,n,count',r,n,len(out),'edges',Counter(sum(map(int.bit_count,g))//2 for g in out),flush=True)
    return sorted(out)

def triangle(g):
    return any(g[i]&g[j] for i in range(len(g)) for j in bits(g[i]))

def brief(n,r):
    gs=gen(n,r)
    print('cap size graphs triangle least-e',r,n,len(gs),sum(map(lambda g: bool(triangle(g)),gs)),
          min([sum(map(int.bit_count,g))//2 for g in gs],default='none'),flush=True)

if __name__=='__main__':
    r,n=map(int,sys.argv[1:3])
    for m in range(1,n+1):
        brief(m,r)

