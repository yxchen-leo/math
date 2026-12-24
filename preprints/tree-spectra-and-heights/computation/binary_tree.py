"""Intrinsic degree-four invariant for trivalent tensor trees with edge ranks 2.

Input format follows tree_bound.py. Read an integer tensor or a homogeneous
pencil in binary physical dimensions. The latter replaces "values" by rows of
"coefficients" in ascending order of X in X^j Y^(d-j).
"""
import argparse
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import gcd, lcm, prod
import json
from pathlib import Path
from tree_bound import read, flatten, smith, upper_power, decimal_up, forest_bound, axis


def cayley(c):
    """Two 2x2 slices in the final axis; determinant discriminant."""
    a=c[0][0][0]*c[1][1][0]-c[0][1][0]*c[1][0][0]
    b=c[0][0][0]*c[1][1][1]+c[0][0][1]*c[1][1][0]
    b-=c[0][1][0]*c[1][0][1]+c[0][1][1]*c[1][0][0]
    e=c[0][0][1]*c[1][1][1]-c[0][1][1]*c[1][0][1]
    return b*b-4*a*e


def det(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def inv(a):
    d=det(a)
    return [[F(a[1][1],d),F(-a[0][1],d)],[F(-a[1][0],d),F(a[0][0],d)]]


def check_tree(d,cuts):
    n=len(d)
    allsites=frozenset(range(n))
    family=frozenset(frozenset(s) for s in cuts)
    both=family|{allsites-s for s in family}
    if n<3 or len(cuts)!=2*n-3 or any(frozenset([i]) not in both for i in range(n)):
        raise ValueError("Need a trivalent tree: every singleton and exactly 2m-3 distinct cuts")
    return allsites,both


def spectrum_interval(weights,free,bits=70):
    """Enclose the normalized exponential using the univariate equation.
    All comparisons, including those bracketing the root, use integers.
    """
    w=sorted(weights)
    K=lcm(*w)
    powers=[K//i for i in w]
    L=free+sum(w)
    def poly(z):
        return z**sum(powers)-sum(z**p for p in powers)-2
    lo,hi=F(1),F(2)
    if poly(hi)==0:
        lo=hi
    else:
        for _ in range(bits):
            x=(lo+hi)/2
            if poly(x)>0:
                hi=x
            else:
                lo=x
    def value(a,b):
        return 2**free*a**K*prod((1+b**(-p))**weight for p,weight in zip(powers,w))
    lower=value(lo,hi)
    upper=value(hi,lo)
    left=1/upper_power(1/lower,1,L,bits)
    right=upper_power(upper,1,L,bits)
    digits=12
    a=(left.numerator*10**digits)//left.denominator
    return dict(branch_weights=w,free_weight=free,lcm=K,powers=powers,
                normalized_interval=[str(a//10**digits)+"."+str(a%10**digits).zfill(digits),
                                     decimal_up(right,digits)])


def two_w_interval(a,b,middle,nonzero,bits=60):
    """Exact rational enclosure of the maximum for two W vertices.
    Here a and b are pairs of positive leaf lengths. For modest integer lengths.
    """
    K=lcm(*a,*b,middle)
    L=sum(a)+sum(b)+middle
    c=K//middle
    def inverse(pair,s):
        # Sum of two decreasing functions, range (0,1] on [1,infinity).
        if not s:
            raise ArithmeticError("Endpoint in inverse entropy slope")
        def value(z):
            return sum(1/(1+z**(K//w)) for w in pair)
        lo,hi=F(1),F(2)
        while value(hi)>s:
            hi*=2
        for _ in range(bits+16):
            z=(lo+hi)/2
            if value(z)>s:
                lo=z
            else:
                hi=z
        return lo,hi
    lo,hi=F(0),F(1,2) if nonzero else F(1)
    for _ in range(bits):
        t=(lo+hi)/2
        u,v=inverse(a,1-t if nonzero else t)
        p,q=inverse(b,1-t)
        x,y=(u*p,v*q) if nonzero else (p/v,q/u)
        left,right=1/(1+y**c),1/(1+x**c)
        if right<t:
            hi=t
        elif left>t:
            lo=t
        else:
            # The fixed-point map g decreases. Its unique fixed point lies
            # between t and g(t) even when the signs are not yet separated.
            lo,hi=max(lo,left),min(hi,right)
            break
    if not lo or hi==1:
        raise ArithmeticError("Need more bisection steps at boundary")
    u=inverse(a,1-lo if nonzero else hi)[0]
    v=inverse(a,1-hi if nonzero else lo)[1]
    p=inverse(b,1-lo)[0]
    q=inverse(b,1-hi)[1]
    x,y=(u*p,v*q) if nonzero else (p/v,q/u)
    def pair_factor(pair,z):
        return prod((1+z**(-K//w))**w for w in pair)
    small=((u*p if nonzero else p)**K * (1+y**(-c))**middle *
           pair_factor(a,v)*pair_factor(b,q))
    large=((v*q if nonzero else q)**K * (1+x**(-c))**middle *
           pair_factor(a,u)*pair_factor(b,p))
    lower=1/upper_power(1/small,1,L,bits)
    upper=upper_power(large,1,L,bits)
    z=(lower.numerator*10**12)//lower.denominator
    return dict(nonzero_pairing=nonzero,leaf_weights=[a,b],middle_weight=middle,
                normalized_interval=[str(z//10**12)+"."+str(z%10**12).zfill(12),
                                     decimal_up(upper,12)])


def invariant(obj,all_roots=True):
    """Compute from integral support bases, with exact index corrections.

    A column pair with a nonzero two-row minor gives a rational basis.
    Its index in the saturated support is the gcd of its two-row minors.
    This lets us avoid computing a Hermite basis explicitly.
    """
    d,v,cuts,lengths=read(obj)
    universe,both=check_tree(d,cuts)

    @lru_cache(None)
    def frame(s):
        side=sorted(s)
        a=flatten(d,v,side)
        if len(a)!=prod(d[i] for i in s):
            a=[list(r) for r in zip(*a)]
        # Rank two is checked for the full tensor below before this routine is called.
        rows=range(len(a))
        u=next(i for i in rows if any(a[i]))
        p=next(j for j,y in enumerate(a[u]) if y)
        w,q=next((i,j) for i in rows for j in range(len(a[0]))
                 if a[u][p]*a[i][j]!=a[i][p]*a[u][j])
        b=[(z[p],z[q]) for z in a]
        minors=[det((b[i],b[j])) for i,j in combinations(rows,2)]
        index=gcd(*minors)
        volume=sum(x*x for x in minors)
        if volume%(index*index):
            raise ArithmeticError("Support volume was not integral")
        words=list(product(*(range(d[i]) for i in side)))
        pivots=[dict(zip(side,words[j])) for j in (u,w)]
        return b,index,volume//index**2,pivots,inv((b[u],b[w]))

    @lru_cache(None)
    def local(s):
        if len(s)==1:
            return None
        subs=[r for r in both if r<s]
        left=max(subs,key=len)
        right=s-left
        if not right or right not in both:
            raise ValueError("Not a binary subtree")
        a,c,g,_,_=frame(s)
        _,cl,gl,p,l=frame(left)
        _,cr,gr,q,r=frame(right)
        def row(x,y):
            b=p[x]|q[y]
            i=0
            for j in sorted(s):
                i=i*d[j]+b[j]
            return a[i]
        h=[[row(x,y) for y in range(2)] for x in range(2)]
        core=[[[sum(l[i][x]*r[j][y]*h[x][y][k] for x,y in product(range(2),repeat=2))
                for k in range(2)] for j in range(2)] for i in range(2)]
        delta=cayley(core)*F((cl*cr)**2,c**2)
        orth=delta*F(gl*gr,g)
        if delta.denominator!=1 or abs(orth)>1:
            raise ArithmeticError("Local integrality or orthonormality bound failed")
        return left,right,int(delta),orth,core

    def collect(s,out):
        if len(s)==1:
            return
        l,r,b,h,_=local(s)
        out.append((s,b,h))
        collect(l,out)
        collect(r,out)

    def one_w(s):
        # Re-root at the unique W vertex and expand its tensor by the three pivots.
        l,r,*_=local(s)
        branches=(l,r,universe-s)
        bases=[frame(a) for a in branches]
        def val(w):
            inds={}
            for u,f in zip(w,bases):
                inds.update(f[3][u])
            idx=0
            for j,size in enumerate(d):
                idx=idx*size+inds[j]
            return v[idx]
        cube={k:val(k) for k in product(range(2),repeat=3)}
        tensor={j:sum(prod(f[4][x][y] for f,x,y in zip(bases,j,k))*z
                      for k,z in cube.items()) for j in cube}
        weights={frozenset(a):b for a,b in zip(cuts,lengths)}
        def expand(side,u):
            seq=[side]
            if len(side)>1:
                left,right,_,_,c=local(side)
                a=[[sum(x*y for x,y in zip(u,c[i][j])) for j in range(2)] for i in range(2)]
                if not det(a):
                    i,j=next((i,j) for i,j in product(range(2),repeat=2) if a[i][j])
                    seq+=expand(left,[a[0][j],a[1][j]])
                    seq+=expand(right,a[i])
            return seq
        paths=[]
        for j,side in enumerate(branches):
            def mat(q):
                def key(i,k):
                    a=[i,k]
                    a.insert(j,q)
                    return tuple(a)
                return [[tensor[key(i,k)] for k in range(2)] for i in range(2)]
            u,z=mat(0),mat(1)
            a,c=det(u),det(z)
            b=det([[x+y for x,y in zip(row,col)] for row,col in zip(u,z)])-a-c
            if b*b!=4*a*c or not (a or c):
                raise ArithmeticError("Expected a nonzero double-root pencil")
            direction=(2*a,b) if a else (0,1)
            seq=expand(side,direction)
            paths.append([x if x in weights else universe-x for x in seq])
        branch_weights=[sum(weights[s] for s in seq) for seq in paths]
        profile=spectrum_interval(branch_weights,sum(lengths)-sum(branch_weights))
        profile["marked_cuts_by_branch"]=[[sorted(s) for s in z] for z in paths]
        profile["branch_weights_in_order"]=branch_weights
        return profile

    ranks=[smith(flatten(d,v,s)) for s in cuts]
    if any(len(r)!=2 for r in ranks):
        raise ValueError(f"Every edge must have rank two, found {[len(r) for r in ranks]}")
    ds=[prod(r) for r in ranks]
    volumes=[frame(frozenset([i]))[2] for i in range(len(d))]
    values=[]
    rows=[]
    for j,s0 in enumerate(cuts):
        s=frozenset(s0)
        out=[]
        collect(s,out)
        collect(universe-s,out)
        delta=ds[j]**2*prod(b for _,b,h in out)
        B=ds[j]**2*frame(s)[2]*frame(universe-s)[2]
        if B*prod(h for _,b,h in out)!=delta*prod(volumes):
            raise ArithmeticError("The infinite-place identity failed")
        if 4*B>sum(x*x for x in v)**2:
            raise ArithmeticError("The Frobenius inequality failed")
        values.append(delta)
        rows.append(dict(reference=sorted(s),d=ds[j],B=B,
                         local=[dict(side=sorted(t),delta=b,orth=str(h)) for t,b,h in out]))
        if not all_roots:
            break
    if len(set(values))!=1 or values[0]%(lcm(*ds)**2):
        raise ArithmeticError("Dependence on the reference edge or divisibility failure")
    ans=dict(delta=values[0],full_tree_price=(values[0]!=0),support_sq=volumes,
             lcm_squared=lcm(*ds)**2,norm_sq=sum(x*x for x in v),checks=rows)
    if all_roots:
        graph=forest_bound(d,cuts,ds,[row["B"] for row in rows],prod(volumes))
        ans["forest"]=graph
        edge={side:i for i,side in enumerate(cuts)}
        def index(side):
            return edge[axis(set(side),d)]
        rooted={}
        for row in rows:
            for entry in row["local"]:
                side=frozenset(entry["side"])
                l,r,*_=local(side)
                key=frozenset((index(side),index(l),index(r)))
                z=entry["delta"]*ds[index(side)]**2
                if rooted.setdefault(key,z)!=z:
                    raise ArithmeticError("Rooted vertex invariant changed")
        z=[rooted[frozenset(v)] for v in graph["vertices"]]
        x=graph["local_lcm"]
        if any(a%(b*b) for a,b in zip(z,x)):
            raise ArithmeticError("Incident-edge square did not divide a vertex invariant")
        residual=[a//(b*b) for a,b in zip(z,x)]
        if graph["component_lcm"]**2*prod(residual)!=values[0]:
            raise ArithmeticError("Vertex factorization failed")
        if abs(values[0])*prod(volumes)*graph["arch_denominator"]>graph["arch_numerator"]:
            raise ArithmeticError("Infinite-place component inequality failed")
        ans["vertex_delta"]=z
        ans["vertex_residual"]=residual
    bad=[c for c in rows[0]["local"] if not c["delta"]]
    ans["W_vertices"]=len(bad)
    if all_roots and len(bad)==1:
        ans["one_W"]=one_w(frozenset(bad[0]["side"]))
    if all_roots and len(bad)==2 and len(d)==4:
        w=dict(zip(cuts,lengths))
        s=next(x for x in cuts if len(x)==2)
        t=sorted(universe-set(s))
        def leaf(j):
            return w[(j,)] if j else w[tuple(range(1,len(d)))]
        crossed=len(smith(flatten(d,v,(s[0],t[0]))))
        if crossed not in (2,4):
            raise ArithmeticError("Unexpected crossing rank for W/W")
        ans["two_W"]=two_w_interval([leaf(j) for j in s],[leaf(j) for j in t],
                                    w[s],crossed==4)
        ans["two_W"]["crossing_rank"]=crossed
    return ans

def homogeneous(obj):
    d=obj["dims"]
    p=obj["coefficients"]
    if not d or any(x!=2 for x in d):
        raise ValueError("This interpolation mode needs binary dimensions at all leaves")
    if not p or any(len(row)!=prod(d) or any(type(x)!=int for x in row) for row in p):
        raise ValueError("Each homogeneous coefficient must be a dense integer tensor")
    base={k:v for k,v in obj.items() if k!="coefficients"}
    a=dict(base,values=[1]*prod(d))
    dims,_,cuts,_=read(a)
    check_tree(dims,cuts)
    degree=len(p)-1
    def specialize(t):
        return [sum(b*t**j for j,b in enumerate(row)) for row in zip(*p)]
    def delta(v):
        ranks=[len(smith(flatten(d,v,s))) for s in cuts]
        if max(ranks)>2:
            raise ValueError("Some edge has generic rank above two")
        if min(ranks)<2:
            return 0
        return invariant(dict(base,values=v),all_roots=False)["delta"]
    # More than 3d points also test vanishing of all 3-minors identically.
    points=[delta(specialize(t)) for t in range(4*degree+1)]
    result=[F(0)]*(4*degree+1)
    term=[F(1)]
    for k in range(4*degree+1):
        for j,z in enumerate(term):
            result[j]+=z*points[0]
        term=[(u-k*v)/(k+1) for u,v in zip([F(0)]+term,term+[F(0)])]
        points=[b-a for a,b in zip(points,points[1:])]
    def evaluate(t):
        return sum(c*t**i for i,c in enumerate(result))
    if result[-1]!=delta(p[-1]) or any(evaluate(t)!=delta(specialize(t)) for t in (-1,-3,4*degree+1)):
        raise ArithmeticError("Interpolation verification failed")
    if not any(result):
        return dict(delta_identically_zero=True,generic_full_rank_and_price=False)
    return dict(delta_identically_zero=False,generic_full_rank_and_price=True,degree=4*degree,
                coefficients_low_to_high=[str(x) for x in result],
                order_at_infinity=len(result)-1-max(i for i,x in enumerate(result) if x))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    args=parser.parse_args()
    try:
        obj=json.loads(args.file.read_text(encoding="utf-8-sig"))
        ans=homogeneous(obj) if "coefficients" in obj else invariant(obj)
    except (OSError,KeyError,ValueError,TypeError) as err:
        parser.error(str(err))
    print(json.dumps(ans,indent=2,ensure_ascii=False))


if __name__=="__main__":
    main()
