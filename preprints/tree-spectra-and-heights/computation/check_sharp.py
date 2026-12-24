"""Verify the universal sharp bound by exact integers and small tree shapes."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from check_reduction import shapes

if not __debug__:
    raise RuntimeError("Run without -O")


def positive(*terms):
    # Each term is coefficient times 1-h(x).  Test whether the sum is > 0.
    unit=lcm(*(Q(c).denominator*x.denominator for c,x in terms))
    val=Q(1)
    for c,x in terms:
        a,b=x.numerator,x.denominator
        assert 0<a<b
        power=Q(c)*unit/b
        assert power.denominator==1
        val*=Q(2**b*a**a*(b-a)**(b-a), b**b)**int(power)
    assert val>1, terms


def constants():
    def C(x):
        return Q(x)/2,Q(1,4)
    positive(C(1),(-1,Q(9,28)))
    positive(C(Q(2,3)),(-1,Q(5,14)))
    # For k=2 the test is an equality. For k>=3 the slope and
    # minimal saving are both strictly stronger.
    for k in range(3,11):
        n=k+2 if k<=6 else 2*k
        positive(C(k),(-1,Q(1,n)))
        positive((k-1,Q(1,n)),(1-k,Q(2,n)),C(-k))
    # 11*C>1, raising to the eighth power.
    assert 27**11>2**8*16**11
    for k in range(3,7):
        positive(C(k),(-1,Q(1,2*(k-1))))
    for k in (5,6):
        positive(C(k),(-1,Q(1,8)))
        positive(C(2*k),(-1,Q(1,2*(k-3))),(-1,Q(1,16)))
    print("PASS strict constants via integer powers for k=1,3..10, the k>=11 cutoff and both pinning cases")


def parts(g,U):
    remain=set(U)
    while remain:
        work=[remain.pop()]
        block=set(work)
        for v in work:
            for u in g[v]:
                if u in remain:
                    remain.remove(u)
                    work.append(u)
                    block.add(u)
        yield block


def visit(g,v,prev):
    yield v
    for u in g[v]:
        if u!=prev:
            yield from visit(g,u,v)


def profile(g,block,other):
    # Map each edge to its smaller mass when block is pinned.
    out={}
    def edge(i,j):
        return min(i,j),max(i,j)
    def install(v,prev,dist):
        val=dist.get(v,0)+sum(install(u,v,dist) for u in g[v] if u!=prev)
        assert 0<val<=Q(1,2)
        out[edge(v,prev)]=val
        return val
    for v in block:
        for u in g[v]:
            if u in block:
                out[edge(u,v)]=Q(1,2)
                continue
            arm=set(visit(g,u,v))
            leaves={i for i in arm if i>=0}
            if not arm&other:
                dist={i:Q(1,2*len(leaves)) for i in leaves}
            else:
                assert other<=arm
                far=set()
                for b in other:
                    for c in g[b]:
                        if c in other:
                            continue
                        side=set(visit(g,c,b))
                        if not side&block:
                            far|={i for i in side if i>=0}
                mid=leaves-far
                assert 1<=len(mid)<=2 and 4<=len(far)<=6
                dist={i:Q(1,8) for i in mid}
                dist.update({i:Q(4-len(mid),8*len(far)) for i in far})
                assert min(dist.values())>=Q(1,16)
            assert install(u,v,dist)==Q(1,2)
    assert len(out)+1==len(g)
    return out


def patterns():
    counts=Counter()
    for m,es in shapes(12):
        g=defaultdict(set)
        for a,b in es:
            g[a].add(b)
            g[b].add(a)
        choices=[v for v in g if v<0 and max(g[v])<0]
        for h in range(1,len(choices)+1):
            k=m-2-h
            if not 3<=k<=6:
                continue
            for U in combinations(choices,h):
                blocks=list(parts(g,U))
                counts[k,len(blocks)]+=1
                if len(blocks)==1:
                    a=profile(g,blocks[0],set())
                    assert max(a.values())==Q(1,2)
                    assert min(a.values())>=Q(1,2*(k-1))
                else:
                    assert len(blocks)==2 and k in (5,6)
                    a=profile(g,*blocks)
                    b=profile(g,*blocks[::-1])
                    path=0
                    for e in a:
                        i,j=sorted([a[e],b[e]])
                        if i>=Q(1,4):
                            path+=1
                        elif i<Q(1,8):
                            assert i>=Q(1,16) and j>=Q(1,2*(k-3))
                    assert path>=2
    print("PASS",sum(counts.values()),"nonclosed reduced patterns (including symmetry duplicates)")
    print("Counts by W vertices and number of GHZ components:",sorted(counts.items()))


if __name__=="__main__":
    constants()
    patterns()
