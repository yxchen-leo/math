"""Exact finite regression tests. Standard library only, no Lean dependency."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from math import gcd, prod
from pathlib import Path
from random import Random
from check_shapes import matrix_data, root_floor, cycle_type
from tree_bound import (bound, support_test, gram_coeff, smith, root_upper, upper_power,
                        allocate, atoms)

HERE=Path(__file__).parent


def matchings(labels):
    if not labels:
        yield ()
        return
    for j in range(1,len(labels)):
        for m in matchings(labels[1:j]+labels[j+1:]):
            yield ((labels[0],labels[j]),)+m


def binary_trees(n):
    """Insert the largest leaf in every edge. Internal vertices are negative."""
    if n==3:
        yield ((0,-1),(1,-1),(2,-1))
        return
    for smaller in binary_trees(n-1):
        for j,(a,b) in enumerate(smaller):
            v=2-n
            yield smaller[:j]+smaller[j+1:]+((a,v),(b,v),(n-1,v))


def check_tree(n,edges,matchlist):
    g=defaultdict(list)
    lengths=[]
    for j,(a,b) in enumerate(edges):
        w=1+((a+5)*(b+7)+2*j)%5
        g[a].append((b,w,j))
        g[b].append((a,w,j))
        lengths.append(w)
    labels=tuple(sorted(g))
    d={}
    vertexpath={}
    edgepath={}
    for root in labels:
        stack=[(root,None,0,0,0)]
        while stack:
            v,parent,x,m,e=stack.pop()
            m |= 1<<labels.index(v)
            d[root,v]=x
            vertexpath[root,v]=m
            edgepath[root,v]=e
            for u,w,j in g[v]:
                if u!=parent:
                    stack.append((u,v,x+w,m,e|(1<<j)))
    # Sides chosen away from leaf 0.
    cuts=[]
    for j,w in enumerate(lengths):
        mask=sum(1<<i for i in range(n) if edgepath[0,i] & (1<<j))
        cuts.append((w,mask))
    cost=sum(w*min(s.bit_count(),n-s.bit_count()) for w,s in cuts)
    med={v:sum(d[i,v] for i in range(n)) for v in g}
    assert min(med.values())==cost
    z=min(med,key=med.get)
    best=-1
    for pairs in matchlist:
        total=0
        common=(1<<len(g))-1
        gap=0
        for a,b in pairs:
            total+=d[a,b]
            common &= vertexpath[a,b]
            # Independently compute distance from median to the pair path.
            if not (vertexpath[a,b] & (1<<labels.index(z))):
                gap+=min(d[v,z] for k,v in enumerate(labels) if vertexpath[a,b] & (1<<k))
        assert total<=cost and (cost==total)==bool(common)
        assert cost-total==2*gap
        best=max(total,best)
    assert best==cost
    return tuple(sorted(s for w,s in cuts))


def trees():
    for n,expected in ((4,3),(6,105),(8,10395)):
        matchlist=list(matchings(tuple(range(n))))
        seen=set()
        for edges in binary_trees(n):
            seen.add(check_tree(n,edges,matchlist))
        assert len(seen)==expected
        check_tree(n,tuple((i,-1) for i in range(n)),matchlist)
        print("leaves",n,"binary trees",len(seen),"+ one star, pairings",(len(seen)+1)*len(matchlist))


def group_codes():
    S3=list(permutations(range(3)))
    sign={p:(3-len(cycle_type(p)))%2 for p in S3}
    codes=[[(a,b,c) for a,b,c in product(S3,repeat=3) if not (sign[a]^sign[b]^sign[c])],
           [(a,b,a,b) for a,b in product(S3,repeat=2) if sign[a]==sign[b]]]
    for c in codes:
        m=len(c[0])
        C=set(c)
        def times(a,b):
            return tuple(tuple(i[t] for t in j) for i,j in zip(a,b))
        assert all(times(a,b) in C for a,b in product(c,repeat=2))
        assert any(times(a,b)!=times(b,a) for a,b in product(c,repeat=2))
        ranks=Counter()
        for mask in range(1,(1<<m)-1):
            rows=defaultdict(set)
            for word in c:
                l=tuple(x for i,x in enumerate(word) if mask&(1<<i))
                r=tuple(x for i,x in enumerate(word) if not mask&(1<<i))
                rows[l].add(r)
            kinds=Counter(frozenset(a) for a in rows.values())
            cols=set().union(*kinds)
            assert all(not x&y for x,y in combinations(kinds,2))
            assert len(set(kinds.values()))==len(set(map(len,kinds)))==1
            assert len(kinds)*len(c)==len(rows)*len(cols)
            ranks[len(kinds)]+=1
        print("nonabelian subgroup size",len(c),"rank distribution",sorted(ranks.items()))


def arithmetic():
    def sample(name):
        return json.loads((HERE/"examples"/(name+".json")).read_text(encoding="utf-8"))
    w=bound(sample("w"))
    sharp=bound(sample("sharp"))
    assert (w["Q_squared"],w["arch_min"],w["uniform_obstructed"])==(900,136,True)
    assert (sharp["Q_squared"],sharp["arch_min"],sharp["uniform_obstructed"])==(100,100,False)
    assert Fraction(27,4)<=Fraction(w["dual"]["exp_price_upper"])<8
    assert support_test(sample("sharp"),1)["status"]=="inconclusive"
    y=sample("plain_w")
    assert not bound(y)["uniform_obstructed"]
    test=support_test(y,1)
    assert test["arithmetic_recheck"]["uniform_obstructed"]
    assert test["limiting_bound"]["exp_price_upper"]=="27/4"
    assert test["limiting_bound"]["normalized_upper_rounded_up"]=="1.8898815749"
    assert support_test(dict(y,lengths=[2,2,2]),1)["limiting_bound"]["exp_price_upper"]=="729/16"
    tall=bound(sample("tall_w"))
    assert tall["Q_squared"]==1 and tall["arch_min"]==50 and tall["support_factor"]==125
    assert tall["uniform_obstructed"] and tall["dual"]["strictly_below_rank_product"]
    # One cut, but both physical ends contribute a support height.
    two=bound(dict(dims=[3,2],values=[1,2,2,4,0,0]))
    assert two["corrected_left"]==two["arch_min"]==25
    # The same rank-two embedding of an equal-weight GHZ tensor must satisfy equality.
    for a,b,c in ((1,1,1),(2,2,2),(5,6,7)):
        vals=[int(i==j==k==0)+((a if i==1 else 1)*(b if j==1 else 1)*(c if k==1 else 1)
              if i*j*k else 0) for i,j,k in product(range(3),repeat=3)]
        ghz=bound(dict(dims=[3,3,3],values=vals))
        assert ghz["corrected_left"]==ghz["arch_min"]==(a*a+1)*(b*b+1)*(c*c+1)
        assert not ghz["uniform_obstructed"]
    try:
        bound(sample("crossing"))
    except ValueError as error:
        assert "Crossing" in str(error)
    else:
        raise AssertionError("crossing input was accepted")
    print("CLI examples: W, rotated GHZ, crossing rejection, plain W orbit and repeated lengths OK")
    print("Support heights: tall W 125>50, two endpoints 25=25, tall GHZ equality checks OK")
    rng=Random(9818)
    for k in range(400):
        m,n=rng.randint(1,4),rng.randint(2,7)
        rows=[[rng.randrange(-7,8)*rng.choice((1,2,5,12)) for j in range(n)] for i in range(m)]
        rows[0][0]=12
        if k%3==0 and m>1:
            rows[-1]=rows[0][:]
        u,es=matrix_data(rows)
        assert tuple(smith(rows))==u
        assert tuple(gram_coeff(rows))==es
        for j in range(1,len(u)+1):
            upper=root_upper(es,j,10)
            floor=root_floor(es,j,1024)
            assert 0<=upper*1024-floor<=1
        a,b=rng.randrange(0,15),rng.randrange(1,23)
        z=Fraction(rng.randrange(1,200),rng.randrange(1,300))
        t=upper_power(z,a,b,16)
        assert t**b>=z**a and (t-Fraction(1,65536))**b<z**a
    print("400 matrices: integer Smith and Gram methods vs full minors; root and power enclosures OK")
    for k in range(400):
        nums=[rng.randrange(1,250)**rng.randrange(1,5) for i in range(12)]
        bases=atoms(nums)
        assert all(gcd(x,y)==1 for x,y in combinations(bases,2))
        data=[dict(smith=nums[i:i+3]) for i in (0,3,6,9)]
        P=allocate(data)
        from math import lcm
        assert prod(prod(a) for a in P)==lcm(*(prod(e['smith']) for e in data))
    print("400 gcd-free allocations vs lcm OK")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assertions")
    arithmetic()
    group_codes()
    trees()
    print("PASS: finite geometric examples and arithmetic regression tests")
