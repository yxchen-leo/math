"""Four-copy price and generic maximum for a trivalent rank-two tree tensor.
Weighted row elimination is exact. Only the search for the trial mixture
uses floats. Tangent bounds can be checked without reproducing that search.
"""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import math
from pathlib import Path
import rectangular_dp as r
import flag_scores as fs
import tree_loss as tl


def edges(g):
    return tuple(sorted((v,u) for v in g for u in g[v] if v<u))


def local(g,W):
    """Maximize given scores on locally possible active sets."""
    root,top=r.tree_data(g,W)
    def visit(v,parent):
        e=r.edge(v,parent)
        if v<0:
            return [(0,()),(g[v][parent],(e,))]
        x,y=[visit(i,v) for i in g[v] if i!=parent]
        values=[]
        for a in (0,1):
            opts=[]
            for b,c in product((0,1),repeat=2):
                if a+b+c==1 or (v in W and a+b+c==3):
                    continue
                opts.append((x[b][0]+y[c][0]+a*g[v][parent],
                             x[b][1]+y[c][1]+((e,) if a else ())))
            values.append(max(opts))
        return values
    u,S=max(visit(root,top))
    return u,tuple(sorted(S))


def all_one_cover(g,W):
    """For each edge, use a leaf path through it (hence all degrees are 0 or 2)."""
    def extend(v,u):
        if v<0:
            return ()
        i=min(i for i in g[v] if i!=u)
        return (r.edge(v,i),)+extend(i,v)
    return {tuple(sorted(extend(i,j)+((i,j),)+extend(j,i))) for i,j in edges(g)}


def as_graph(g,score):
    return {i:{j:score[r.edge(i,j)] for j in g[i]} for i in g}


def interval(g,W,pairs,mix,digits,generic=False,oracle=r.direct):
    """For a supplied feasible mixture compute the height and tangent bounds."""
    es=edges(g)
    if not mix or any(m<=0 or type(m)!=int for m in mix.values()):
        raise ValueError("expected a positive integer mixture")
    if any(len(B)!=len(set(B)) or not set(B)<=set(es) for B in mix):
        raise ValueError("invalid active set")
    total=sum(mix.values())
    base_lo=base_hi=low=F(0)
    slope={}
    scale=10**(digits+6)
    for i,j in es:
        w=g[i][j]
        x=F(sum(n for B,n in mix.items() if (i,j) in B),total)
        if not 0<x<=1:
            raise ValueError("the mixture must cover every edge")
        u,v=tl.binary_log(2/(2-x))
        a,b=tl.binary_log((2-x)/x)
        base_lo+=w*u
        base_hi+=w*v
        low+=F(w,2)*a*x
        slope[i,j]=math.ceil(F(w,2)*b*scale)
    weighted=as_graph(g,slope)
    value,active=local(weighted,W) if generic else oracle(weighted,W,pairs)
    return low+base_lo,base_hi+F(value,scale),active,slope


def improve(g,dist,iterations=900):
    """Exchange mass between two sets. No floating comparison certifies a bound."""
    es=edges(g)
    weights=[g[i][j] for i,j in es]
    columns=list(dist)
    include={B:tuple(j for j,e in enumerate(es) if e in B) for B in columns}
    def gradient(w,x):
        x=min(1.,max(1e-290,x))
        return w*0.5*math.log2((2-x)/x)
    for _ in range(iterations):
        p=[math.fsum(dist[B] for B in columns if e in B) for e in es]
        grads=[gradient(w,x) for w,x in zip(weights,p)]
        z={B:math.fsum(grads[i] for i in include[B]) for B in columns}
        best=max(columns,key=z.get)
        worst=min((B for B in columns if dist[B]>1e-21),key=z.get)
        if z[best]-z[worst]<3e-14*max(1,z[best]):
            break
        direction=tuple((i,int(i in include[best])-int(i in include[worst]))
                        for i in range(len(es)) if (i in include[best])!=(i in include[worst]))
        def der(t):
            return math.fsum(d*gradient(weights[i],p[i]+d*t) for i,d in direction)
        a,b=0.,dist[worst]
        if der(b)>=0:
            amount=b
        else:
            for _ in range(55):
                mid=(a+b)*.5
                if der(mid)>0:
                    a=mid
                else:
                    b=mid
            amount=(a+b)*.5
        if not amount:
            break
        dist[worst]-=amount
        dist[best]+=amount


def run(g,W,pairs,digits=9,generic=False,budget=100,oracle=r.direct):
    if not 1<=digits<=15 or not 1<=budget<=10000:
        raise ValueError("choose digits 1..15, steps 1..10000")
    es=edges(g)
    if generic:
        start=sorted(all_one_cover(g,W))
    else:
        # A single (2,2) projection is nonzero by rank two.
        start=[(e,) for e in es]
    dist={B:1/len(start) for B in start}
    best_low=F(-1)
    tol=F(1,10**digits)
    for n in range(1,budget+1):
        improve(g,dist)
        mix={B:max(1,round(a*10**20)) for B,a in dist.items() if a>1e-20}
        for e in es:
            if not any(e in B for B in mix):
                B=next(B for B in start if e in B)
                mix[B]=1
        lo,hi,new,slope=interval(g,W,pairs,mix,digits,generic,oracle)
        if not 0<=lo<=hi:
            raise ArithmeticError("inconsistent bounds")
        if lo>best_low or (lo==best_low and hi<best_high):
            best_low,best_high,best_mix=lo,hi,mix
        if hi-lo<=tol:
            best_low,best_high,best_mix=lo,hi,mix
            break
        if new in dist and n>len(dist)+3:
            break
        dist.setdefault(new,0.)
    total=sum(g[i][j] for i,j in es)
    return dict(interval=tl.digits(best_low,min(F(total),best_high),digits+1),
                tolerance_met=best_high-best_low<=tol,iterations=n,
                mixture=[dict(weight=a,selected=B) for B,a in best_mix.items()])


def verify(g,W,pairs,report,digits,generic,oracle=r.direct):
    """Verify feasibility and the rational enclosures using only the mixture."""
    mix={tuple(map(tuple,q["selected"])):q["weight"] for q in report["mixture"]}
    for B in mix:
        if generic:
            for v in g:
                n=sum(r.edge(v,i) in B for i in g[v])
                if v>=0 and (n==1 or (v in W and n==3)):
                    raise ValueError("invalid local pattern")
        else:
            h=as_graph(g,{e:int(e in B) for e in edges(g)})
            if oracle(h,W,pairs)[0]!=len(B):
                raise ValueError("claimed set does not survive projection")
    lo,hi,_,_=interval(g,W,pairs,mix,digits,generic,oracle)
    a,b=map(F,report["interval"])
    if not (a<=lo<=min(F(sum(g[i][j] for i,j in edges(g))),hi)<=b):
        raise ValueError("reported enclosure is inconsistent")
    if report["tolerance_met"] and hi-lo>F(1,10**digits):
        raise ValueError("tolerance flag is inconsistent")
    return True


def estimate(obj,digits=9,detail=False,verify_all=False,budget=100):
    g,_,_=tl.graph(obj)
    W=obj["W"]
    # Also check vertex labels, integer matrix dimensions, and invertibility.
    linear=r.analyze(obj)
    pairs={(i,j):tuple(map(tuple,M)) for i,j,M in obj.get("pairings",[])}
    lower=run(g,W,pairs,digits,False,budget,fs.optimum)
    upper=run(g,W,pairs,digits,True,budget)
    if verify_all:
        verify(g,W,pairs,lower,digits,False)
        verify(g,W,pairs,upper,digits,True)
        # Recheck the same feasible sets and support plane using 2D directions.
        verify(g,W,pairs,lower,digits,False,fs.optimum)
        if fs.solve(g,W,pairs).score!=linear["actual_score"]:
            raise ArithmeticError("independent directional score failed")
    monomial=all((a==0 and d==0) or (b==0 and c==0)
                 for (a,b),(c,d) in pairs.values())
    all_W=set(W)=={v for v in g if v>=0}
    hi=min(F(upper["interval"][1]),F(lower["interval"][1]))
    if F(lower["interval"][0])>hi:
        raise ArithmeticError("lower and upper bounds contradict each other")
    ans=dict(four_copy_price=lower,generic_maximum=upper,monomial=monomial,all_W=all_W,
             actual_price_interval=[lower["interval"][0],
                                    lower["interval"][1] if F(lower["interval"][1])<=hi
                                    else upper["interval"][1]],
             directional_cross_check=verify_all,
             linear_four_copy_score=linear["actual_score"])
    if not detail:
        for data in [lower,upper]:
            data.pop("mixture")
    return ans


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--digits",type=int,default=9)
    parser.add_argument("--steps",type=int,default=100)
    parser.add_argument("--detail",action="store_true")
    parser.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    try:
        data=json.loads(args.file.read_text(encoding="utf-8-sig"))
        print(json.dumps(estimate(data,args.digits,args.detail,args.verify,args.steps),indent=2))
    except (ValueError,KeyError,TypeError,OSError) as e:
        parser.error(str(e))


if __name__=="__main__":
    main()
