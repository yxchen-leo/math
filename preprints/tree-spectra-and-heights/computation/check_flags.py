"""Cross-check the directional recursion by direct four-copy linear algebra."""
import json
import random
from itertools import product
from math import prod
from functools import lru_cache
import rectangular_dp as r
import flag_scores as f
from signed_tree import inside


@lru_cache(None)
def power(x):
    return tuple(prod(x[i] for i in word) for word in r.bits)


@lru_cache(None)
def dual(x):
    return power((-x[1],x[0]))


def compare(g,W,pairs,stats,branches):
    """Check every message, not only the root value."""
    profiles={}
    root,top=r.tree_data(g,W)
    p=f.solve(g,W,pairs,branches,lambda v,w,A:profiles.__setitem__((v,w),A))
    def visit(v,w):
        if v<0:
            raw=[(0,x,()) for x in r.unit4]
        else:
            one,two=[visit(i,v) for i in g[v] if i!=w]
            raw=[(a+b,r.merge4(v in W,x,y),()) for a,x,_ in one for b,y,_ in two]
        G=r.pairing(pairs,w,v)
        def all_rows():
            for val,x,_ in raw:
                if any(x):
                    y=r.apply4(G,x)
                    yield val,y,()
                    yield val+g[v][w],r.project(y),()
        rows=r.compress(all_rows())
        P=profiles[v,w]
        assert P.score==rows[0][0],(g,W,pairs,v,w,P,rows[0])
        assert P.active==max(val for val,x,_ in rows if any(r.project(x))),(v,w,P)
        if P.preferred:
            top_rows=[x for val,x,_ in rows if val==P.score]
            assert top_rows==[r.primitive(power(P.preferred))],(v,w,P,top_rows)
            stats["pure"]+=1
        for u in set(P.exceptions)|{(0,1),(1,0),(1,1),(1,-1),(1,2),(2,1),(5,-3)}:
            d=max(val for val,x,_ in rows if r.dot(dual(u),x))
            assert d==P.test(u),(v,w,P,u,d,g,W,pairs)
            stats["tests"]+=1
        stats["edges"]+=1
        return rows
    assert visit(root,top)[0][0]==p.score
    val,used=f.optimum(g,W,pairs)
    assert val==p.score==sum(g[a][b] for a,b in used)
    mask={i:{j:int(r.edge(i,j) in used) for j in g[i]} for i in g}
    assert r.direct(mask,W,pairs)[0]==len(used)
    for t in (top,-1,-2):
        assert f.solve(g,W,pairs,top=t).score==p.score
    stats["trees"]+=1


def random_tree(m,rng):
    edges=[(-1,0),(-2,0),(-3,0)]
    for v in range(1,m-2):
        x,y=edges.pop(rng.randrange(len(edges)))
        edges.extend([(x,v),(v,y),(v,-v-3)])
    g={}
    for i,j in edges:
        c=rng.randint(0,2) if min(i,j)>=0 else rng.randint(0,25)
        g.setdefault(i,{})[j]=g.setdefault(j,{})[i]=c
    return g


def run():
    stats=dict(trees=0,edges=0,tests=0,pure=0)
    branches={}
    with open("examples/nine_mixed.json",encoding="utf-8") as inp:
        obj=json.load(inp)
    g,W,pairs=f.data(obj)
    compare(g,W,pairs,stats,branches)
    assert f.analyze(obj,True)["linear_score"]==32
    rng=random.Random(360923233)
    ms=[(x,y) for x,y in product(product((-1,0,1),repeat=2),repeat=2) if r.det(x,y)]
    big=[(x,y) for x,y in product(product((-2,-1,1,3),repeat=2),repeat=2) if r.det(x,y)]
    for j in range(360):
        m=rng.randint(3,16)
        g=random_tree(m,rng)
        W={i for i in range(m-2) if rng.randrange(4)}
        if j%6==1:
            W=set(range(m-2))
        elif j%6==2:
            W=set(range(m-3))
        pool=[r.I,r.X] if j%5==0 else big if j%5==1 else ms
        pairs={e:rng.choice(pool) for e in inside(g)}
        compare(g,W,pairs,stats,branches)
    # Force two regular W outputs, or a regular and a singular one,
    # at each of the two possible parent vertex types.
    for w in (False,True):
        for P,Q in product((r.I,r.X,((1,1),(1,-1))),repeat=2):
            for s,t in [(1,4),(4,1),(4,4),(0,4)]:
                g={}
                for i,j,c in [(0,-5,1),(0,1,0),(0,2,0),(1,-1,s),(1,-2,s),(2,-3,t),(2,-4,t)]:
                    g.setdefault(i,{})[j]=g.setdefault(j,{})[i]=c
                W={1,2}|({0} if w else set())
                compare(g,W,{(0,1):P,(0,2):Q},stats,branches)
    print("PASS four-copy score, boundary rectangle, pure tests, forced directions",stats)
    print("PASS low-bit optimum recovery and independent rectangular witness verification for every tree")
    print("PASS independent scores at three choices of root, including repeated choices on small trees")
    print("branch counts",sorted(branches.items()))
    assert len(branches)==12
    for m in (32,64,96,128):
        g=random_tree(m,rng)
        W={i for i in range(m-2) if rng.randrange(4)}
        pairs={e:rng.choice(ms) for e in inside(g)}
        score=f.solve(g,W,pairs).score
        assert all(f.solve(g,W,pairs,top=v).score==score for v in g if v<0)
    print("PASS root independence at every leaf of trees with 32, 64, 96, 128 leaves")
    for invalid in [dict(obj,W=[999]),dict(obj,pairings=[[0,1,((1,2),(2,4))]]),
                    dict(obj,pairings=obj["pairings"]*2),dict(obj,pairings=[[1,0,r.I]])]:
        try:
            f.analyze(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    print("PASS 4 rejected inputs")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    run()
