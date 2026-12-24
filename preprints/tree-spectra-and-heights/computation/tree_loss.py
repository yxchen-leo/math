"""Worst total spectral loss per discriminant order, for small trivalent trees.

The tree may be supplied without a tensor: use "leaves", "cuts", "lengths".
Files using the "dims" format are accepted. Tensor values are ignored.
The search covers all nonempty subsets of internal vertices.
Decimal Newton steps propose strictly positive rational probabilities.
Tangent bounds, comparisons, and the final logarithm enclosures use fractions.
"""
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from math import prod
from pathlib import Path
from tree_bound import stars, read, decimal_up
from binary_tree import check_tree


def graph(obj):
    m=obj.get("leaves")
    if m is None:
        m=len(obj["dims"])
    if type(m)!=int or m<3:
        raise ValueError("Use at least three leaves")
    data={k:obj[k] for k in ("cuts","lengths") if k in obj}
    d,_,cuts,weights=read(dict(data,dims=[1]*m,values=[1]))
    check_tree(d,cuts)
    groups,_=stars(d,cuts)
    # Internal labels are 0,...,m-3, physical leaf i has label -1-i.
    g={v:{} for v in range(-m,m-2)}
    for i,(side,w) in enumerate(zip(cuts,weights)):
        ends=[v for v,es in enumerate(groups) if i in es]
        if len(side)==m-1:
            ends.append(-1)
        if len(side)==1:
            ends.append(-1-side[0])
        u,v=ends
        g[u][v]=g[v][u]=w
    if any(len(ns)!=(1 if v<0 else 3) for v,ns in g.items()):
        raise ValueError("Not a reduced trivalent tree")
    return g,groups,cuts


def reduce_tree(g,keep):
    """Remove an unmarked interior vertex incident to a terminal; combine weights."""
    g={i:dict(v) for i,v in g.items()}
    while True:
        pair=next(((v,u) for v in sorted(g) if v>=0 and v not in keep
                   for u in sorted(g[v]) if u<0),None)
        if pair is None:
            break
        v,u=pair
        a,b=[k for k in g[v] if k!=u]
        w=sum(g[v].values())
        del g[u],g[v],g[a][v],g[b][v]
        g[a][b]=g[b][a]=w
    return g


def profile(g,pin=None):
    # Canonical rooting at a free terminal lets isomorphic weighted trees
    # use the same exact tangent certificate regardless of labels.
    leaves=[i for i in g if i<0 and i!=pin]
    def key(v,parent):
        if v<0 and parent is not None:
            return (0 if v!=pin else 1,),[v]
        sub=sorted((w,key(j,v)) for j,w in g[v].items() if j!=parent)
        return (2,tuple((w,t[0]) for w,t in sub)),[a for w,t in sub for a in t[1]]
    (_,rest),first=min((key(v,None),v) for v in leaves)
    leaves=[first]+[v for v in rest if v!=pin]
    if pin is not None:
        leaves.append(pin)
    length=sum(sum(x.values()) for x in g.values())//2
    terminal={v:i for i,v in enumerate(leaves)}
    out=[]
    def visit(v,parent):
        sub={terminal[v]} if v<0 else set()
        for u,w in g[v].items():
            if u==parent:
                continue
            side=visit(u,v)
            sub.update(side)
            out.append((tuple(sorted(side)),w))
        return sub
    assert visit(leaves[0],None)==set(range(len(leaves)))
    return len(leaves),tuple(sorted(out)),length


def solve(A,b):
    a=[row[:]+[d] for row,d in zip(A,b)]
    n=len(a)
    for j in range(n):
        k=max(range(j,n),key=lambda i:abs(a[i][j]))
        a[j],a[k]=a[k],a[j]
        piv=a[j][j]
        if not piv:
            raise ArithmeticError("Newton matrix lost precision")
        a[j]=[z/piv for z in a[j]]
        for i in range(n):
            if i!=j:
                t=a[i][j]
                a[i]=[x-t*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]


def propose(m,es,pinned=False):
    """Maximize a strictly concave sum of entropies over positive leaf masses."""
    with localcontext() as ctx:
        ctx.prec=64
        n=m-int(pinned)
        p=[D("0.5")/n]*n+[D("0.5")] if pinned else [D(1)/m]*m
        # No cut contains leaf 0, so p[1:] give independent coordinates.
        def obj(s):
            if min(s)<=0:
                return None
            q=[sum(s[i] for i in side) for side,w in es]
            if min(q)<=0 or max(q)>=1:
                return None
            return sum(-w*(z*z.ln()+(1-z)*(1-z).ln()) for z,(_,w) in zip(q,es))
        for _ in range(60):
            A=[[D(0)]*(n-1) for _ in range(n-1)]
            b=[D(0)]*(n-1)
            for side,w in es:
                q=sum(p[i] for i in side)
                if not 0<q<1:
                    break
                grad=w*((1-q).ln()-q.ln())
                force=w/(q*(1-q))
                for i in side:
                    if i>=n:
                        continue
                    b[i-1]+=grad
                    for j in side:
                        if j<n:
                            A[i-1][j-1]+=force
            else:
                if not b or max(map(abs,b))<D("1e-24"):
                    break
                direction=solve(A,b)
                direction=[-sum(direction)]+direction+([D(0)] if pinned else [])
                step=D(1)
                for x,v in zip(p,direction):
                    if v<0:
                        step=min(step,-x*D("0.9")/v)
                old=obj(p)
                for _ in range(70):
                    new=[x+step*v for x,v in zip(p,direction)]
                    val=obj(new)
                    if val is not None and val>=old:
                        p=new
                        break
                    step/=2
                else:
                    break
                continue
            break
        # A positive rational approximation suffices, independently of convergence.
        mass=[max(1,int(x*10**30)) for x in p[:n]]
        if pinned:
            mass.append(sum(mass))
        total=sum(mass)
        return tuple(F(x,total) for x in mass)


def tangent(p,es,pinned=False):
    if min(p)<=0 or sum(p)!=1:
        raise ArithmeticError("Strictly positive probability vector required")
    base=F(1)
    factors=[F(1)]*len(p)
    for side,w in es:
        q=sum(p[i] for i in side)
        base/=(1-q)**w
        f=((1-q)/q)**w
        for i in side:
            factors[i]*=f
    if pinned:
        if p[-1]!=F(1,2):
            raise ArithmeticError("Expected a balanced anchor")
        c=base*base*factors[-1]
        return c*min(factors[:-1]),c*max(factors[:-1])
    return base*min(factors),base*max(factors)


@lru_cache(None)
def W_price(m,es,L):
    try:
        p=propose(m,es)
    except ArithmeticError:
        p=(F(1,m),)*m
    lo,hi=tangent(p,es)
    return max(F(1),lo),min(F(2**L),hi),p


@lru_cache(None)
def pinned_price_squared(m,es,L):
    try:
        p=propose(m,es,True)
    except ArithmeticError:
        p=(F(1,2*(m-1)),)*(m-1)+(F(1,2),)
    lo,hi=tangent(p,es,True)
    return max(F(1),lo),min(F(2**(2*L)),hi),p


def pin_at(g,v):
    """Force uniform shapes at a GHZ vertex. Each arm gets half mass at the new leaf."""
    if v<0 or len(g[v])!=3:
        raise ValueError("Pin at an interior vertex")
    anchor=min(g)-1
    for child,w in g[v].items():
        arm={anchor:{child:w}}
        def visit(i,parent):
            arm[i]={j:a for j,a in g[i].items() if j!=v}
            for j in g[i]:
                if j!=parent:
                    visit(j,i)
        visit(child,v)
        arm[child][anchor]=w
        key=profile(arm,anchor)
        yield key,pinned_price_squared(*key)


def ln_unit(z):
    """Enclose log(z) for rational 1<=z<=2 using the atanh series."""
    assert 1<=z<=2
    t=(z-1)/(z+1)
    a=t
    s=F(0)
    for k in range(24):
        s+=2*a/(2*k+1)
        a*=t*t
    return s,s+2*a/(49*(1-t*t))


LN_TWO=ln_unit(F(2))


@lru_cache(65536)
def binary_log(z):
    """Dyadically enclose before applying the log, keeping denominators small."""
    assert z>=1
    e=z.numerator.bit_length()-z.denominator.bit_length()
    if F(2)**e>z:
        e-=1
    y=z/(F(2)**e)
    unit=1<<72
    floor=y.numerator*unit//y.denominator
    a=ln_unit(F(floor,unit))[0]
    b=ln_unit(min(F(2),F(floor+1,unit)))[1]
    return e+a/LN_TWO[1],e+b/LN_TWO[0]


def digits(lo,hi,places=12):
    k=lo.numerator*10**places//lo.denominator
    return [str(k//10**places)+"."+str(k%10**places).zfill(places),decimal_up(hi,places)]


def subsets(s):
    for k in range(1,len(s)+1):
        yield from combinations(s,k)


def loss(obj,detail=False):
    g,groups,cuts=graph(obj)
    vertices=tuple(sorted(v for v in g if v>=0))
    path=all(sum(u>=0 for u in g[v])<=2 for v in vertices)
    records=[]
    L=profile(g)[2]
    for selected in subsets(vertices):
        small=reduce_tree(g,selected)
        closure=tuple(sorted(v for v in small if v>=0))
        m,es,T=profile(small)
        if L!=T:
            raise ArithmeticError("Length changed during reduction")
        lo,hi,p=W_price(m,es,L)
        if hi<lo:
            raise ArithmeticError("Inconsistent tangent bounds")
        bottom=binary_log(F(2**L)/hi)[0]/len(selected)
        top=binary_log(F(2**L)/lo)[1]/len(selected)
        used=None
        for v in closure:
            if v in selected:
                continue
            arms=list(pin_at(small,v))
            if sum(key[2] for key,val in arms)!=L:
                raise ArithmeticError("Arm lengths did not sum to total")
            pinned_lo=prod(val[0] for key,val in arms)
            pinned_hi=prod(val[1] for key,val in arms)
            a=binary_log(F(2**(2*L))/pinned_hi)[0]/(2*len(selected))
            b=binary_log(F(2**(2*L))/pinned_lo)[1]/(2*len(selected))
            bottom=min(bottom,a)
            if b<top:
                used=(v,arms)
                top=b
        records.append((bottom,top,selected,closure,es,p,used))
    # Only closed sets have a matching construction. Every set gives an upper bound.
    witness=max((r for r in records if r[2]==r[3]),key=lambda r:r[0])
    worst=max(records,key=lambda r:r[1])
    unknown=[r for r in records if r[2]!=r[3] and r[1]>witness[0]]
    def output(r):
        low,high,S,C,es,p,used=r
        t=dict(marked=S,median_closure=C,attainable_family=(S==C),
               comparison_bits=digits(low,high),pinned_vertex=None if used is None else used[0])
        if detail:
            t.update(reduced_cuts_and_lengths=es,trial_mass=list(map(str,p)))
            if used is not None:
                t["arms"]=[dict(cuts_and_lengths=key[1],trial_mass=list(map(str,val[2])))
                            for key,val in used[1]]
        return t
    ans=dict(total_length=L,internal_path=path,cuts=cuts,vertices=groups,
             subset_count=len(records),unresolved_competitors=len(unknown),
             sharp_constant_bits_enclosure=digits(witness[0],worst[1]),
             lower_witness=output(witness),upper_candidate=output(worst))
    if detail:
        ans["all_comparisons"]=list(map(output,records))
    return ans


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--detail",action="store_true")
    args=parser.parse_args()
    try:
        obj=json.loads(args.file.read_text(encoding="utf-8-sig"))
        print(json.dumps(loss(obj,args.detail),indent=2,ensure_ascii=False))
    except (ValueError,KeyError,TypeError,OSError) as e:
        parser.error(str(e))


if __name__=="__main__":
    main()
