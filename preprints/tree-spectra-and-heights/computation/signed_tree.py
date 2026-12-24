"""Entropy of binary W/GHZ tree networks with a bit flip on selected edges.

The optimization uses only the incidence probabilities. Rational supporting
planes and two dynamic programs enclose the optimum without rounding beliefs.
The CLI computes sharp worst loss by the four-copy comparison theorem.
"""
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from functools import lru_cache
import tree_loss as tl


def edge(i,j):
    return min(i,j),max(i,j)


def inside(g):
    return tuple(sorted((i,j) for i in g for j in g[i] if 0<=i<j))


def model(g,W,flips):
    """Each row: parent, child, length, whether flipped, affine probability.
    At a W-vertex exactly one incident half-edge is one. At a GHZ all agree.
    """
    W=frozenset(W)
    if not W or any(i<0 or i not in g for i in W):
        raise ValueError("choose at least one interior vertex as W")
    flips=frozenset(edge(i,j) for i,j in flips)
    if not flips.issubset(inside(g)):
        raise ValueError("only internal edges need flips")
    root=min(W)
    n=len(W)+1
    one=(1,)+(0,)*n
    initial=[]
    rows=[]
    def sub(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def var(p):
        i=len(initial)
        initial.append(p)
        return (0,)+tuple(int(j==i) for j in range(n))
    def visit(v,back,u,prob):
        children=sorted(i for i in g[v] if i!=back)
        if v<0:
            assert not children
            return
        if back is None:
            a=var(F(1,3))
            b=var(F(1,3))
            outputs=[(a,F(1,3)),(b,F(1,3)),(sub(sub(one,a),b),F(1,3))]
        elif v in W:
            p=(1-prob)/2
            a=var(p)
            outputs=[(a,p),(sub(sub(one,u),a),p)]
        else:
            outputs=[(u,prob)]*2
        assert len(children)==len(outputs)
        for w,(row,p) in zip(children,outputs):
            flip=edge(v,w) in flips
            rows.append((v,w,g[v][w],flip,row))
            visit(w,v,sub(one,row) if flip else row,1-p if flip else p)
    visit(root,None,None,None)
    assert n==len(initial) and len(rows)+1==len(g)
    return root,W,tuple(rows),tuple(initial)


def evaluate(rows,x):
    return tuple(row[0]+sum(a*p for a,p in zip(row[1:],x) if a) for *_,row in rows)


def propose(rows,initial):
    """Use a line search to propose one feasible interior rational point."""
    n=len(initial)
    with localcontext() as ctx:
        ctx.prec=66
        x=[D(p.numerator)/p.denominator for p in initial]
        def value(q):
            if not all(0<p<1 for p in q):
                return None
            return sum(-w*(p*p.ln()+(1-p)*(1-p).ln()) for p,(_,_,w,_,_) in zip(q,rows))
        for _ in range(85):
            q=evaluate(rows,x)
            old=value(q)
            if old is None:
                return initial
            A=[[D(0)]*n for _ in x]
            b=[D(0)]*n
            for p,(_,_,w,_,row) in zip(q,rows):
                h=w*((1-p).ln()-p.ln())
                d=w/(p*(1-p))
                indices=[(i,j) for i,j in enumerate(row[1:]) if j]
                for i,u in indices:
                    b[i]+=u*h
                    for j,v in indices:
                        A[i][j]+=u*v*d
            if max(map(abs,b))<D("1e-25"):
                break
            step=tl.solve(A,b)
            amount=D(1)
            for p,(_,_,_,_,row) in zip(q,rows):
                change=sum(a*y for a,y in zip(row[1:],step) if a)
                if change>0:
                    amount=min(amount,D("0.92")*(1-p)/change)
                if change<0:
                    amount=min(amount,D("0.92")*p/(-change))
            for _ in range(80):
                cand=[t+amount*y for t,y in zip(x,step)]
                test=value(evaluate(rows,cand))
                if test is not None and test>=old:
                    x=cand
                    break
                amount/=2
            else:
                break
        for bits in (32,50):
            approx=tuple(F(int(v*10**bits),10**bits) for v in x)
            if all(0<p<1 for p in evaluate(rows,approx)):
                return approx
        return initial


def bounds(root,W,rows,x):
    """Tangent values at deterministic configurations, minimized/maximized by DP."""
    q=evaluate(rows,x)
    if not all(0<p<1 for p in q):
        raise ValueError("need an interior point")
    base=F(1)
    kids={}
    for p,(v,u,w,flip,_) in zip(q,rows):
        base/=(1-p)**w
        kids.setdefault(v,[]).append((u,flip,((1-p)/p)**w))
    @lru_cache(None)
    def dp(v,back):
        if v<0:
            return F(1),F(1)
        low=[]
        high=[]
        for choice in product((0,1),repeat=len(kids[v])):
            bits=choice if back is None else (back,)+choice
            if (sum(bits)!=1 if v in W else min(bits)!=max(bits)):
                continue
            a=b=F(1)
            for bit,(u,flip,R) in zip(choice,kids[v]):
                c,d=dp(u,bit^int(flip))
                a*=c*(R if bit else 1)
                b*=d*(R if bit else 1)
            low.append(a)
            high.append(b)
        return min(low),max(high)
    a,b=dp(root,None)
    return base*a,base*b


@lru_cache(8192)
def enclose(root,W,rows,initial):
    try:
        x=propose(rows,initial)
    except ArithmeticError:
        x=initial
    a,b=bounds(root,W,rows,x)
    L=sum(w for _,_,w,_,_ in rows)
    lo=max(F(1),a)
    hi=min(F(2**L),b)
    if lo>hi:
        raise ArithmeticError("inconsistent price bounds")
    return (tl.binary_log(F(2**L)/hi)[0],tl.binary_log(F(2**L)/lo)[1],x)


def options(g,W,all_signs=False):
    """Exact candidates. Use shorter proven lists for zero and one remaining centre."""
    normal=sorted(v for v in g if v>=0 and v not in W)
    es=inside(g)
    if not normal and not all_signs:
        yield es
    elif len(normal)==1 and not all_signs:
        v,=normal
        assert all(i in W for i in g[v])
        for i in sorted(g[v]):
            yield tuple(e for e in es if e!=edge(v,i))
    else:
        # Complementing all labels at a GHZ vertex changes no entropies.
        # Pick one parent edge at every normal vertex and make its sign free of flips.
        root=min(W)
        drop=set()
        def visit(v,p):
            if v<0:
                return
            if v in normal:
                drop.add(edge(v,p))
            for u in g[v]:
                if u!=p:
                    visit(u,v)
        visit(root,None)
        remain=[e for e in es if e not in drop]
        for mask in range(1<<len(remain)):
            yield tuple(e for i,e in enumerate(remain) if (mask>>i)&1)


def compare(obj,detail=False,all_signs=False):
    g,groups,cuts=tl.graph(obj)
    old=tl.loss(obj,True)
    records=[]
    for item in old["all_comparisons"]:
        W=item["marked"]
        small=tl.reduce_tree(g,W)
        normals=sorted(i for i in small if i>=0 and i not in W)
        r=dict(marked=W,remaining_normal=normals)
        if not normals and not all_signs:
            r["exact_formula"]=True
            r["interval"]=item["comparison_bits"]
            r["signs_checked"]=1
            r["flips"]=inside(small)
        else:
            data=[]
            for flips in options(small,W,all_signs):
                m=model(small,W,flips)
                a,b,x=enclose(*m)
                data.append((a/len(W),b/len(W),flips,m,x))
            old_hi=F(item["comparison_bits"][1])
            r["signs_checked"]=len(data)
            r["exact_formula"]=True
            if data:
                a,_,f,m,x=max(data,key=lambda t:t[0])
                b=min(old_hi,max(u[1] for u in data))
                assert a<=b
                r["flips"]=f
                if detail:
                    r["edge_probabilities"]=[(v,u,str(t)) for (v,u,_,_,_),t
                                              in zip(m[2],evaluate(m[2],x))]
                    r["constructed_intervals"]=[dict(flips=h,rate=tl.digits(d,e))
                                                  for d,e,h,_,_ in data]
            else:
                raise ArithmeticError("empty sign list")
            r["interval"]=tl.digits(a,b)
            r["prior_upper"]=item["comparison_bits"][1]
        records.append(r)
    low_record=max(records,key=lambda r:F(r["interval"][0]))
    high_record=max(records,key=lambda r:F(r["interval"][1]))
    left,right=low_record["interval"][0],high_record["interval"][1]
    unresolved=[r["marked"] for r in records if not r["exact_formula"]
                and F(r["interval"][1])>F(left)]
    ans=dict(vertices=groups,cuts=cuts,subsets=len(records),
             exact_subsets=sum(r["exact_formula"] for r in records),
             sharp_constant_bits_enclosure=[left,right],lower_witness=low_record,
             upper_candidate=high_record,unresolved_competitors=unresolved)
    if detail:
        ans["all_comparisons"]=records
    return ans


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--detail",action="store_true")
    parser.add_argument("--all-signs",action="store_true",
                        help="Enumerate every sign up to GHZ swaps even with zero/one remaining centre.")
    args=parser.parse_args()
    try:
        obj=json.loads(args.file.read_text(encoding="utf-8-sig"))
        print(json.dumps(compare(obj,args.detail,args.all_signs),indent=2))
    except (ValueError,KeyError,TypeError,OSError) as e:
        parser.error(str(e))


if __name__=="__main__":
    main()
