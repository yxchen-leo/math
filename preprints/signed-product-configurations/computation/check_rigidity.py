"""Test equality and small deficits for coordinate product cliques.

No dependencies. Construct a finite field by a polynomial quotient and
check every nonzero element has an inverse. Normalize two points to 0
and 1. Enumerate all remaining compatible points from the two product
conditions, then every clique of the required sizes. The predicted list
is built independently from powers of Frobenius only after enumeration.
This calculation is not used in the mathematical proof.
"""
from collections import Counter
from itertools import product, permutations, combinations
from math import prod
from pathlib import Path
import argparse
import json

class Field:
    def __init__(self, p, poly):
        assert 2 <= p and all(p % t for t in range(2,p))
        pwr = len(poly)
        Q = self.size = p**pwr
        self.p = p
        def digits(t):
            return [(t//(p**i)) % p for i in range(pwr)]
        def number(c):
            return sum((v % p)*(p**i) for i,v in enumerate(c))
        def subtract(x,y):
            return number([a-b for a,b in zip(x,y)])
        def multiply(x,y):
            a=[0]*(2*pwr-1)
            for i,c in enumerate(x):
                for j,d in enumerate(y):
                    a[i+j]+=c*d
            for i in range(len(a)-1,pwr-1,-1):
                for j,v in enumerate(poly):
                    a[i-pwr+j]-=v*a[i]
            return number(a[:pwr])
        rows=list(map(digits,range(Q)))
        self.sub=[[subtract(x,y) for y in rows] for x in rows]
        self.mul=[[multiply(x,y) for y in rows] for x in rows]
        self.inv=[None]+[row.index(1) for row in self.mul[1:]]
        assert all(sorted(row)==list(range(Q)) for row in self.mul[1:])

    def power(self,x,n):
        w=1
        while n:
            if n%2:
                w=self.mul[w][x]
            n//=2
            x=self.mul[x][x]
        return w

def candidates(F,qs):
    n=len(qs)
    sub, mul, inv = F.sub,F.mul,F.inv
    ys=range(2,F.size)
    pw=[[F.power(x,q-1) for x in range(F.size)] for q in qs]
    def good(x,y):
        value=1
        for a,b,f in zip(x,y,pw):
            value=mul[value][f[sub[a][b]]]
        return value==1
    O=(0,)*n
    I=(1,)*n
    extra=[]
    # Given the product of the first n-1 coordinates, look up the final one.
    last={}
    for z in ys:
        last.setdefault(pw[-1][z],[]).append(z)
    for x in product(ys,repeat=n-1):
        a=1
        for c,b in zip(x,pw):
            a=mul[a][b[c]]
        for t in last.get(inv[a],[]):
            v=x+(t,)
            if good(v,I):
                assert good(v,O)
                extra.append(v)
    if F.size**n <= 100000:
        brute=[v for v in product(range(F.size),repeat=n) if good(v,O) and good(v,I)]
        assert sorted(extra)==sorted(brute)
    return extra,good

def enumerate_large(points,good,at_least):
    """Enumerate every clique with at least at_least vertices, with a coloring bound."""
    n=len(points)
    neighbors=[0]*n
    for i,x in enumerate(points):
        for j in range(i):
            if good(x,points[j]):
                neighbors[i]|=1<<j
                neighbors[j]|=1<<i
    def color_bound(c):
        vertices=[]
        bounds=[]
        label=0
        # Greedy color classes are independent sets. Every prefix is
        # covered by at most the color number of its final member.
        while c:
            label+=1
            s=c
            while s:
                bit=s&-s
                i=bit.bit_length()-1
                vertices.append(i)
                bounds.append(label)
                s &= ~(bit|neighbors[i])
                c ^= bit
        return vertices,bounds
    nodes=0
    found=set()
    def extend(x,c):
        nonlocal nodes
        nodes+=1
        if len(x)>=at_least:
            key=tuple(sorted(x))
            assert key not in found
            found.add(key)
        if not c or len(x)+c.bit_count()<at_least:
            return
        order,bound=color_bound(c)
        for i,b in zip(reversed(order),reversed(bound)):
            if len(x)+b<at_least:
                return
            c^=1<<i
            extend(x+(i,),c&neighbors[i])
    extend((),(1<<n)-1)
    return found,nodes

def expected(F,qs,points):
    m=prod(qs)
    target={}
    if F.size<m or (F.size-1)%(m-1):
        return target
    lookup={v:i for i,v in enumerate(points)}
    ts=[t for t in range(2,F.size) if F.power(t,m)==t]
    assert len(ts)==m-2
    for order in permutations(range(1,len(qs))):
        full=[]
        for t in ts:
            v=[0]*len(qs)
            k=1
            for j in (0,)+order:
                v[j]=F.power(t,k)
                k*=qs[j]
            full.append(lookup[tuple(v)])
        full=tuple(sorted(full))
        for missing in range(min(qs)):
            for part in combinations(full,m-2-missing):
                assert part not in target,('completion not unique',part)
                target[part]=full
    return target

def verify(p,poly,qs):
    F=Field(p,poly)
    n=len(qs)
    assert n>=2
    m=prod(qs)
    pts,good=candidates(F,qs)
    found,nodes=enumerate_large(pts,good,m-min(qs)-1)
    predicted=expected(F,qs,pts)
    assert found==set(predicted),(p,qs,len(found),len(predicted))
    counts=Counter(len(k)+2 for k in found)
    return dict(characteristic=p,modulus_low_coeffs=poly,field_size=F.size,
                factors=qs,normalized_candidates=len(pts),branch_nodes=nodes,
                threshold=m-min(qs)+1,by_clique_size={str(k):counts[k] for k in sorted(counts)})

CASES=[
    (2,[1,1],(2,2)),(2,[1,1,0],(2,2)),(2,[1,1,0],(2,2,2)),
    (2,[1,1,0],(2,4)),(2,[1,1,0,0],(2,2,2,2)),
    (2,[1,1,0,0],(4,4)),(2,[1,1,0,0],(2,2,4)),
    (3,[1,0],(3,3)),(3,[1,2,0],(3,3)),(3,[1,2,0],(3,3,3)),
    (3,[1,2,0],(3,9)),(5,[2,0],(5,5)),
]
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--out',type=Path)
    opts=ap.parse_args()
    if not __debug__:
        raise SystemExit('Assertions are required.')
    ans=[]
    for p,poly,qs in CASES:
        r=verify(p,poly,qs)
        print(r['field_size'],qs,r['normalized_candidates'],r['branch_nodes'],r['by_clique_size'],flush=True)
        ans.append(r)
    data=(json.dumps(ans,indent=1,sort_keys=True)+'\n').encode()
    ref=Path(__file__).with_name('rigidity-counts.json')
    if ref.is_file():
        assert ref.read_bytes()==data
    if opts.out:
        opts.out.write_bytes(data)
    print('PASS',len(ans),'finite tests')
if __name__=='__main__':
    main()
