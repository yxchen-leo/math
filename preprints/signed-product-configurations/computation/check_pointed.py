"""Independent search with only the origin fixed. Python standard library.

The field tables are shared with check_rigidity. Here we sort by the first
coordinate and extend cliques without a graph coloring routine or a second
fixed point. Count the sets containing 0 and recover the unpointed count
by translation. Check both against the formulas in the note.
"""
from check_rigidity import Field
from itertools import product
from math import comb, gcd, factorial, prod
from collections import Counter
from pathlib import Path
import json, argparse

def count(p, poly, qs):
    F = Field(p, poly)
    r = F.size
    n = len(qs)
    h = [q-1 for q in qs]
    m = prod(qs)
    low = m - min(qs) + 1
    def compatible(a,b):
        x=1
        for i in range(n):
            y=F.sub[a[i]][b[i]]
            if not y:
                return False
            for _ in range(h[i]):
                x=F.mul[x][y]
        return x==1
    origin=(0,)*n
    initial=[v for v in product(range(1,r),repeat=n) if compatible(origin,v)]
    kernel=(r-1)**(n-1) * gcd(r-1,*h)
    assert len(initial)==kernel
    high=Counter()
    visits=0
    def walk(size,candidates):
        nonlocal visits
        visits+=1
        if size>=low:
            high[size]+=1
        if size+len({x[0] for x in candidates})<low:
            return
        for i,x in enumerate(candidates):
            # A clique admits just one ordering by first coordinate.
            rem=[y for y in candidates[i+1:] if x[0]<y[0] and compatible(x,y)]
            walk(size+1,rem)
    walk(1,initial)
    assert not high or max(high)<=m
    total={}
    for d in range(min(qs)):
        size=m-d
        expected=kernel*factorial(n-1)*comb(m-2,d) if (r-1)%(m-1)==0 else 0
        assert high[size]*(size-1)==expected
        assert r**n*high[size]%size==0
        total[str(size)]=r**n*high[size]//size
    return dict(field_size=r,characteristic=p,modulus_low_coeffs=poly,factors=qs,
                visited=visits,through_origin=dict(sorted(high.items())),unpointed=total)

cases=[
    (2,[1,1],(2,2)), (2,[1,1,0],(2,2)),
    (2,[1,1,0],(2,2,2)), (2,[1,1,0],(2,4)),
    (3,[1,0],(3,3)), (2,[1,1,0,0],(2,2)),
    (2,[1,1,0,0],(4,4))
]
if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions are required")
    ap=argparse.ArgumentParser()
    ap.add_argument('--out',type=Path)
    opts=ap.parse_args()
    results=[]
    for args in cases:
        r=count(*args)
        print(r['field_size'],args[-1],r['visited'],r['unpointed'],flush=True)
        results.append(r)
    data=(json.dumps(results,indent=1,sort_keys=True)+'\n').encode()
    ref=Path(__file__).with_name('pointed-counts.json')
    if ref.exists():
        assert ref.read_bytes()==data
    if opts.out:
        opts.out.write_bytes(data)
    print('PASS',len(results),'pointed tests')
