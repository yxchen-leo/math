"""Exact two-copy tree score, including higher-valence W vertices.
Only integer matrix entries and positive integer edge lengths are read.
All interior vertices must be W. Internal labels are nonnegative.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import rectangular_dp as r
import tree_loss as tl


unit=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))


def project2(a):
    return (0,a[1]-a[2],a[2]-a[1],0)


@lru_cache(None)
def square(G):
    return tuple(tuple(G[i//2][j//2]*G[i%2][j%2] for j in range(4)) for i in range(4))


def join(a,b):
    # Product in Z[x,y]/(x^2,y^2) for the two excitation counters.
    p,q,s,t=a
    u,v,w,z=b
    return (p*u,q*u+p*v,s*u+p*w,t*u+q*w+s*v+p*z)


def direct2(g,W,pairs):
    root,top=r.tree_data(g,W)
    if set(W)!={i for i in g if i>=0}:
        raise ValueError("internal vertices must all be W")
    def visit(u,v):
        if u<0:
            raw=[(0,z,()) for z in unit]
        else:
            rows=[(0,unit[0],())]
            for i in sorted(g[u]):
                if i==v:
                    continue
                branch=visit(i,u)
                rows=r.compress((a+b,join(x,y),s+t) for a,x,s in rows for b,y,t in branch)
            raw=[(a,x[::-1],s) for a,x,s in rows]
        G=square(r.pairing(pairs,v,u))
        def all_rows():
            for a,x,s in raw:
                z=tuple(r.dot(row,x) for row in G)
                yield a,z,s
                yield a+g[u][v],project2(z),s+(r.edge(u,v),)
        return r.compress(all_rows())
    value,_,used=visit(root,top)[0]
    assert sum(g[i][j] for i,j in used)==value
    return value,tuple(sorted(used))


def unpack(obj):
    if "edges" not in obj:
        g,_,_=tl.graph(obj)
    else:
        g={}
        for i,j,w in obj["edges"]:
            if not all(type(t)==int for t in (i,j,w)) or i==j or w<=0 or j in g.get(i,{}):
                raise ValueError("expected a non-repeated edge with positive integer length")
            g.setdefault(i,{})[j]=w
            g.setdefault(j,{})[i]=w
        if not g or min(g)>=0 or max(g)<0:
            raise ValueError("need leaves and at least one internal vertex")
        seen=set()
        stack=[min(g)]
        while stack:
            u=stack.pop()
            if u in seen:
                continue
            seen.add(u)
            stack.extend(g[u])
            if (u<0 and len(g[u])!=1) or (u>=0 and len(g[u])<3):
                raise ValueError("negative labels denote leaves; others need degree at least three")
        if len(seen)!=len(g) or len(obj["edges"])+1!=len(g):
            raise ValueError("expected a connected tree")
    W=sorted(i for i in g if i>=0)
    if "W" in obj and (not all(type(v)==int for v in obj["W"]) or sorted(obj["W"])!=W):
        raise ValueError("internal vertices must all be W")
    pairs={}
    for i,j,M in obj.get("pairings",[]):
        if type(i)!=int or type(j)!=int or (i,j) not in r.inside(g) or (i,j) in pairs:
            raise ValueError("use increasing labels of an internal edge, at most once")
        if len(M)!=2 or any(len(row)!=2 or any(type(z)!=int for z in row) for row in M):
            raise ValueError("need a two by two integer matrix")
        if not r.det(*M):
            raise ValueError("singular matrix")
        pairs[i,j]=tuple(map(tuple,M))
    return g,W,pairs


def estimate(obj,digits=9,budget=100,verify=False,detail=False):
    import four_price as fp
    g,W,pairs=unpack(obj)
    value,B=direct2(g,W,pairs)
    price=fp.run(g,W,pairs,digits,False,budget,oracle=direct2)
    if verify:
        fp.verify(g,W,pairs,price,digits,False,oracle=direct2)
    if not detail:
        price.pop("mixture")
    return dict(linear_two_copy_score=value,selected_edges=B,actual_price=price)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--digits",type=int,default=9)
    parser.add_argument("--steps",type=int,default=100)
    parser.add_argument("--verify",action="store_true")
    parser.add_argument("--detail",action="store_true")
    args=parser.parse_args()
    try:
        obj=json.loads(args.file.read_text(encoding="utf-8-sig"))
        print(json.dumps(estimate(obj,args.digits,args.steps,args.verify,args.detail),indent=2))
    except (ValueError,KeyError,TypeError,OSError) as e:
        parser.error(str(e))


if __name__=="__main__":
    main()
