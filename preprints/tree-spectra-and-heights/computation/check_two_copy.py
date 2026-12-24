"""Independently check path forests, two versus four copies and a moving double-W pencil."""
from itertools import product
from math import prod
from fractions import Fraction as F
import random
import json
import two_copy as tc
import rectangular_dp as r
import four_price as fp
import tree_loss as tl
from check_reduction import shapes
from check_forest import sides
from binary_tree import invariant


def possible(g,pairs,B):
    # Contract the *single-copy* residual on each assignment of the unselected leaves.
    left=[v for v in g if v<0 and r.edge(v,next(iter(g[v]))) not in B]
    def rec(v,parent,word):
        active=parent is not None and r.edge(v,parent) in B
        if v<0:
            return 1 if active else r.basis[word[v]]
        scale=1
        inputs=[]
        for u in g[v]:
            if u==parent:
                continue
            z=rec(u,v,word)
            if r.edge(v,u) in B:
                scale*=z
            else:
                inputs.append(tuple(r.dot(row,z) for row in r.pairing(pairs,v,u)))
        chosen=any(r.edge(v,i) in B for i in g[v])
        z0=prod(x for x,y in inputs)*scale
        if chosen:
            return z0 if parent is None or active else (z0,0)
        z1=sum(y*prod(a for j,(a,b) in enumerate(inputs) if j!=i)
               for i,(x,y) in enumerate(inputs))*scale
        return z1 if parent is None else (z1,z0)
    return any(rec(max(g),None,dict(zip(left,word))) for word in product((0,1),repeat=len(left)))


def enumerate_paths(g,pairs,all_tests=False):
    W=[i for i in g if i>=0]
    es=fp.edges(g)
    # A set of selected leaves of even size determines the parity on all cuts.
    def paths():
        for mask in range(1<<len(es)):
            B={e for i,e in enumerate(es) if mask>>i&1}
            if all(sum(r.edge(v,u) in B for u in g[v]) in (0,2) for v in W):
                yield B
    val=attempts=ok=0
    for B in paths():
        attempts+=1
        yes=possible(g,pairs,B)
        if all_tests:
            p=fp.as_graph(g,{e:int(e in B) for e in es})
            assert (tc.direct2(p,W,pairs)[0]==len(B))==yes
        if yes:
            val=max(val,sum(g[i][j] for i,j in B))
            ok+=1
    a,used=tc.direct2(g,W,pairs)
    assert a==val
    if all(len(g[i])==3 for i in W):
        assert r.direct(g,W,pairs)[0]==val
    return attempts,ok


def compare():
    rng=random.Random(82599)
    options=[r.I,r.X,((1,-1),(0,1)),((1,1),(1,-1)),((1,0),(-1,1)),((2,1),(3,1))]
    count=candidates=possible_count=0
    for m,E in shapes(8):
        g=tl.graph(dict(leaves=m,cuts=sides(m,E)))[0]
        for j in range(6):
            for u,v in fp.edges(g):
                g[u][v]=g[v][u]=rng.randint(0,14)
            P={e:rng.choice(options) for e in r.inside(g)}
            a,b=enumerate_paths(g,P,m<=6)
            count+=1
            candidates+=a
            possible_count+=b
    print(f"PASS {count} all-W trees through 8 leaves, two-copy and four-copy scores vs residuals")
    print(f"PASS {candidates} path sets, {possible_count} survive, {candidates-possible_count} vanish")


def higher():
    with open("examples/w_higher.json",encoding="utf-8") as f:
        data=json.load(f)
    g,W,pairs=tc.unpack(data)
    assert sorted(len(g[i]) for i in W)==[4,4,5]
    a,b=enumerate_paths(g,pairs,True)
    z=tc.estimate(data,verify=True)
    assert z["linear_two_copy_score"]==10
    assert z["actual_price"]["interval"]==["13.0203172228","13.0203172229"]
    print("PASS degrees 4, 5, 4;",a,"path sets,",b,"survive; price",z["actual_price"]["interval"])
    for m in range(3,12):
        star={"edges":[[0,-1-i,1] for i in range(m)]}
        z=tc.estimate(star,verify=True)
        # H=m h(1/m) and 2^H=m^m/(m-1)^(m-1).
        lo,hi=tl.binary_log(F(m**m,(m-1)**(m-1)))
        x,y=map(F,z["actual_price"]["interval"])
        assert max(x,lo)<=min(y,hi)
    print("PASS 9 star-tree prices vs m h(1/m)")
    for bad in ({"edges":[[0,-1,1],[0,-2,1]]},dict(data,W=[0,1]),
                dict(data,pairings=[[0,1,[[1,2],[2,4]]]])):
        try:
            tc.unpack(bad)
        except ValueError:
            continue
        raise AssertionError("bad input accepted")
    print("PASS 3 rejected inputs")


def pencil():
    obj=dict(dims=[2]*4,cuts=[[0],[1],[2],[3],[0,1]])
    def tensor(A,B):
        u=(0,1,1,0)
        v=(1,0,0,0)
        g=(2*A,B,B,0)
        h=(0,A,A,2*B)
        return [u[i]*g[j]+v[i]*h[j] for i,j in product(range(4),repeat=2)]
    def J(t):
        return sum((-1)**i.bit_count()*t[i]*t[15-i] for i in range(16))
    count=0
    for a,b in product(range(-4,5),repeat=2):
        if not (a or b):
            continue
        t=tensor(a,b)
        assert J(t)==4*b*b and sum(x*x for x in t)==10*a*a+8*b*b
        result=invariant(dict(obj,values=t))
        assert result["delta"]==0 and result["W_vertices"]==2
        assert result["two_W"]["nonzero_pairing"]==bool(b)
        # Verify the unnormalised projection by all 16 swaps on the two copies.
        for x,y in product(range(16),repeat=2):
            value=sum((-1)**k.bit_count()*t[(x&~k)|(y&k)]*t[(y&~k)|(x&k)] for k in range(16))
            assert value==(J(t)*(-1)**x.bit_count() if x+y==15 else 0)
        count+=1
    print(f"PASS {count} moving double-W fibers with all 256 two-copy coordinates, norms and J")
    different=0
    for d in range(1,13):
        # Homogeneous coordinates (X:Y); A=Y^d, B=product(X-jY).
        for a,b in [(i,1) for i in range(-1,d+2)]+[(1,0)]:
            A=b**d
            B=prod(a-i*b for i in range(1,d+1))
            assert (not J(tensor(A,B)))==(b!=0 and 1<=a<=d)
        different+=d
    print(f"PASS {different} prescribed distinct exceptional points in 12 degrees, including infinity check")
    # The two possible normal forms have independent signed-network optimizer checks.
    val=[]
    for M in [r.X,r.I]:
        z=tc.estimate(dict(obj,W=[0,1],pairings=[[0,1,M]]),digits=11,verify=True)
        assert z["actual_price"]["tolerance_met"]
        val.append(tuple(map(F,z["actual_price"]["interval"])))
    left=val[1][0]-val[0][1]
    right=val[1][1]-val[0][0]
    assert F("0.38434815011")<left<=right<F("0.38434815013")
    print("PASS infimum and supremum four-leaf prices, gap",tl.digits(left,right))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    compare()
    higher()
    pencil()
