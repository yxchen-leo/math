"""Exact linear objectives for joint (2,2) projections on binary trees.

Use nonnegative integer costs, local W or copy tensors, and invertible integer
2 by 2 internal pairings. Labels agree with tree_loss.py. The direct calculation
keeps up to sixteen vectors per edge. The comparison calculation keeps three
scores and chooses a system of bit flips.
"""
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import argparse
import json
from signed_tree import edge,inside
from tree_loss import graph


I=((1,0),(0,1))
X=((0,1),(1,0))
basis=((1,0),(0,1))
bits=tuple(product((0,1),repeat=4))
unit4=tuple(tuple(int(i==j) for j in range(16)) for i in range(16))
pair_a=tuple((a-b)*(c-d) for a,b,c,d in bits)
pair_b=tuple((a-c)*(b-d) for a,b,c,d in bits)


def primitive(u):
    d=gcd(*u)
    if not d:
        return u
    if next(t for t in u if t)<0:
        d=-d
    return tuple(t//d for t in u)


def det(u,v):
    return u[0]*v[1]-u[1]*v[0]


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def project(u):
    """Six times the orthogonal projection onto shape (2,2) for four qubits."""
    a,b=dot(pair_a,u),dot(pair_b,u)
    return tuple((2*a-b)*x+(2*b-a)*y for x,y in zip(pair_a,pair_b))


def pairing(pairs,parent,child):
    a,b=pairs.get(edge(parent,child),I)
    if not det(a,b):
        raise ValueError("pairings must be invertible")
    return (a,b) if parent<child else ((a[0],b[0]),(a[1],b[1]))


@lru_cache(None)
def power4(G):
    return tuple(tuple(G[x[0]][y[0]]*G[x[1]][y[1]]*G[x[2]][y[2]]*G[x[3]][y[3]]
                       for y in bits) for x in bits)


def apply4(G,u):
    if G==I:
        return u
    if G==X:
        return u[::-1]
    return tuple(dot(row,u) for row in power4(G))


def combine(w,u,v):
    if w:
        return (u[1]*v[0]+u[0]*v[1],u[0]*v[0])
    return (u[0]*v[0],u[1]*v[1])


terms=tuple(tuple((i,(15^k)^i) for i in range(16) if not i&k) for k in range(16))


def merge4(w,u,v):
    if not w:
        return tuple(a*b for a,b in zip(u,v))
    return tuple(sum(u[i]*v[j] for i,j in row) for row in terms)


def tree_data(g,W):
    if not set(W)<={i for i in g if i>=0}:
        raise ValueError("bad W label")
    if any(type(x)!=int or x<0 for v in g.values() for x in v.values()):
        raise ValueError("need nonnegative integer scores")
    top=min(g)
    if top>=0 or len(g[top])!=1:
        raise ValueError("expected a physical leaf")
    return next(iter(g[top])),top


def compress(candidates):
    """Keep a basis for the span at every possible score threshold."""
    pivots={}
    chosen=[]
    for value,z,used in sorted(candidates,key=lambda r:-r[0]):
        if not any(z):
            continue
        u=z
        while any(u):
            i=next(j for j,t in enumerate(u) if t)
            if i not in pivots:
                pivots[i]=primitive(u)
                # Keep the original row so its claimed active set is valid.
                chosen.append((value,primitive(z),used))
                break
            v=pivots[i]
            u=primitive(tuple(a*v[i]-b*u[i] for a,b in zip(u,v)))
        if len(chosen)==16:
            break
    return chosen


def direct(g,W,pairs):
    """Compute the best actual set of jointly nonvanishing projections on four copies."""
    root,top=tree_data(g,W)
    def visit(u,v):
        if u<0:
            raw=[(0,x,()) for x in unit4]
        else:
            left,right=[visit(i,u) for i in sorted(g[u]) if i!=v]
            raw=[(a+b,merge4(u in W,x,y),s+t)
                 for a,x,s in left for b,y,t in right]
        e=edge(u,v)
        G=pairing(pairs,v,u)
        def all_rows():
            for val,z,used in raw:
                if any(z):
                    y=apply4(G,z)
                    yield val,y,used
                    yield val+g[u][v],project(y),used+(e,)
        return compress(all_rows())
    score,vec,used=visit(root,top)[0]
    assert score==sum(g[u][v] for u,v in used)
    return score,tuple(sorted(used))


def signed_score(g,W,flips):
    """Maximum cost of ternary assignments on the specified signed model."""
    root,top=tree_data(g,W)
    def visit(u,v):
        if u<0:
            return g[u][v],0,0
        (a,b,c),(d,e,f)=[visit(i,u) for i in sorted(g[u]) if i!=v]
        if u in W:
            active=max(a+e,b+d)
            low=max(a+d,b+f,c+e)
            high=b+e
        else:
            active=a+d
            low=b+e
            high=c+f
        if edge(u,v) in flips:
            low,high=high,low
        return active+g[u][v],low,high
    return max(visit(root,top))


def compare(g,W,pairs):
    """Assign flips and propagate two independent actual lines plus the rectangle."""
    root,top=tree_data(g,W)
    flips=set()
    def visit(u,v):
        def swap(child,rec):
            active,R=rec
            if child>=0:
                flips.symmetric_difference_update({edge(u,child)})
            return active,R[::-1]
        if u<0:
            active=g[u][v]
            rows=((0,basis[0]),(0,basis[1]))
        else:
            i,j=[t for t in sorted(g[u]) if t!=v]
            A,B=visit(i,u),visit(j,u)
            if u in W:
                if not A[1][0][1][0]:
                    A=swap(i,A)
                if not B[1][0][1][0]:
                    B=swap(j,B)
                h,((a,x),(b,y))=A
                k,((c,r),(d,s))=B
                assert x[0] and r[0]
                active=g[u][v]+max(h+c,a+k)
                zero=max([(h+k,basis[0]),(a+d,combine(True,x,s)),(b+c,combine(True,y,r))],
                         key=lambda z:z[0])
                one=(a+c,combine(True,x,r))
                rows=(zero,one)
            else:
                if A[1][0][0]<A[1][1][0]:
                    A=swap(i,A)
                if B[1][0][0]<B[1][1][0]:
                    B=swap(j,B)
                h,((a,x),(b,y))=A
                k,((c,r),(d,s))=B
                active=g[u][v]+h+k
                w=combine(False,x,r)
                if any(w):
                    # The second product need not come from the two second choices.
                    other=next(t for t in (combine(False,p,q) for p in (x,y)
                                            for q in (r,s)) if det(w,t))
                    rows=((a+c,w),(b+d,other))
                else:
                    swap(j,B)
                    rows=((a+d,combine(False,x,s)),(b+c,combine(False,y,r)))
        G=pairing(pairs,v,u)
        moved=tuple((c,primitive((dot(G[0],x),dot(G[1],x)))) for c,x in rows)
        assert det(moved[0][1],moved[1][1])
        return active,moved
    a,((b,_),(c,_))=visit(root,top)
    answer=max(a,b,c)
    assert signed_score(g,W,flips)==answer
    return answer,tuple(sorted(flips))


def analyze(obj):
    g,groups,cuts=graph(obj)
    W=obj["W"]
    if not isinstance(W,list) or any(type(i)!=int for i in W) or len(W)!=len(set(W)):
        raise ValueError("W should be a list of distinct interior vertex labels")
    pairs={}
    for i,j,M in obj.get("pairings",[]):
        if type(i)!=int or type(j)!=int or (i,j) not in inside(g) or (i,j) in pairs:
            raise ValueError("supply each internal pair in increasing order, at most once")
        if len(M)!=2 or any(len(row)!=2 or any(type(z)!=int for z in row) for row in M):
            raise ValueError("need a two by two integer matrix")
        pairs[i,j]=tuple(map(tuple,M))
    lower,flips=compare(g,W,pairs)
    actual,selected=direct(g,W,pairs)
    if actual<lower:
        raise ArithmeticError("score comparison failed")
    return dict(vertices=groups,cuts=cuts,W=W,actual_score=actual,
                selected_edges=selected,signed_score=lower,flips=flips)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    data=parser.parse_args()
    try:
        print(json.dumps(analyze(json.loads(data.file.read_text(encoding="utf-8-sig"))),indent=2))
    except (ValueError,KeyError,TypeError,OSError) as e:
        parser.error(str(e))


if __name__=="__main__":
    main()
