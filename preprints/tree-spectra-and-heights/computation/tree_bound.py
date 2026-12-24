"""Exact upper tests for a positive integer weighted laminar tensor spectrum.

Run: python tree_bound.py examples/w.json
Input dimensions and coordinates in row-major order, cuts on 0-based axes.
Each cut must be nonempty and proper. Complements count as the same cut.
No third-party dependencies. Practical scope: small dense tensors.
All certification uses integers. Floating point selects a rational parameter only.
"""
import argparse
import json
from fractions import Fraction
from itertools import combinations,product
from math import gcd, lcm, log, exp, prod, isqrt, comb
from pathlib import Path


def axis(s, dims):
    if not s or not s < set(range(len(dims))):
        raise ValueError("Each cut must be a nonempty proper subset of the axis set")
    if 0 in s:
        s=set(range(len(dims)))-s
    return tuple(sorted(s))


def read(obj):
    d = obj["dims"]
    v = obj["values"]
    if len(d)<2 or any(type(x)!=int or x<1 for x in d):
        raise ValueError("At least two positive integer dimensions are needed")
    if len(v)!=prod(d) or not any(v) or any(type(x)!=int for x in v):
        raise ValueError("Expected a nonzero dense integer tensor in row-major order")
    cuts = obj.get("cuts", [[i] for i in range(len(d))])
    weights = obj.get("lengths", [1]*len(cuts))
    if not cuts or len(weights)!=len(cuts) or any(type(w)!=int or w<=0 for w in weights):
        raise ValueError("Positive integer lengths, one per cut, are required")
    merged = {}
    for cut,w in zip(cuts,weights):
        if any(type(i)!=int for i in cut) or len(set(cut))!=len(cut):
            raise ValueError("Each cut needs distinct integer labels")
        key=axis(set(cut),d)
        merged[key]=merged.get(key,0)+w
    for s,t in combinations(map(set,merged),2):
        if s&t and s-t and t-s:
            raise ValueError(f"Crossing cuts: {sorted(s)}, {sorted(t)}")
    return d,v,list(merged),list(merged.values())


def flatten(d,v,s):
    def idx(word,rows):
        j=0
        for i,x in enumerate(word):
            if (i in s)==rows:
                j=j*d[i]+x
        return j
    m=prod(d[i] for i in s)
    n=len(v)//m
    left=m<=n
    if not left:
        m,n=n,m
    a=[[0]*n for _ in range(m)]
    for x,w in zip(v,product(*(range(q) for q in d))):
        a[idx(w,left)][idx(w,not left)]=x
    return a


def smith(matrix):
    """Euclidean row/column operations, ensuring each pivot divides the tail."""
    a=[list(row) for row in matrix]
    m,n=len(a),len(a[0])
    out=[]
    def swapcols(j,l):
        for row in a:
            row[j],row[l]=row[l],row[j]
    for k in range(min(m,n)):
        loc=next(((i,j) for i in range(k,m) for j in range(k,n) if a[i][j]),None)
        if loc is None:
            break
        i,j=loc
        a[i],a[k]=a[k],a[i]
        swapcols(j,k)
        while True:
            i=next((i for i in range(k+1,m) if a[i][k]),None)
            if i is not None:
                q=a[i][k]//a[k][k]
                a[i]=[x-q*y for x,y in zip(a[i],a[k])]
                if a[i][k]:
                    a[i],a[k]=a[k],a[i]
                continue
            j=next((j for j in range(k+1,n) if a[k][j]),None)
            if j is not None:
                q=a[k][j]//a[k][k]
                for row in a:
                    row[j]-=q*row[k]
                if a[k][j]:
                    swapcols(j,k)
                continue
            bad=next((i for i in range(k+1,m) if any(x%a[k][k] for x in a[i][k+1:])),None)
            if bad is None:
                break
            a[k]=[x+y for x,y in zip(a[k],a[bad])]
        out.append(abs(a[k][k]))
    if not all(y%x==0 for x,y in zip(out,out[1:])):
        raise ArithmeticError("Smith divisibility check failed")
    return out


def gram_coeff(a):
    """Elementary symmetric functions of positive squared singular values."""
    g=[[sum(x*y for x,y in zip(u,v)) for v in a] for u in a]
    p=g
    es=[1]
    traces=[]
    for k in range(1,len(g)+1):
        traces.append(sum(row[i] for i,row in enumerate(p)))
        x=sum((-1)**j*t*es[k-1-j] for j,t in enumerate(traces))
        if x%k or x<0:
            raise ArithmeticError("Invalid Newton sum")
        if not x:
            break
        es.append(x//k)
        if k<len(g):
            p=[[sum(x*y for x,y in zip(u,v)) for v in g] for u in p]
    return es


def support_volume(d,v,i,rank):
    """Squared covolume of the saturated support on physical axis i."""
    return side_volume(d,v,(i,),rank)


def side_volume(d,v,side,rank):
    """Squared covolume on the indicated set of axes, in physical coordinates."""
    dim=prod(d[i] for i in side)
    if rank==dim:
        return 1
    a=flatten(d,v,side)
    cols=zip(*a) if len(a)==dim else a
    pivots={}
    chosen=[]
    for col in cols:
        w=list(col)
        for k,p in pivots.items():
            if w[k]:
                w=[p[k]*x-w[k]*y for x,y in zip(w,p)]
                g=gcd(*w)
                if g:
                    w=[x//g for x in w]
        if any(w):
            chosen.append(list(col))
            pivots[next(j for j,x in enumerate(w) if x)]=w
            if len(chosen)==rank:
                break
    c=prod(smith(chosen))
    b=gram_coeff(chosen)[-1]
    if len(chosen)!=rank or b%(c*c):
        raise ArithmeticError("Saturated support check failed")
    return b//(c*c)


def atoms(integers):
    # Factor into pairwise coprime bases. Primality tests are unnecessary here.
    out=set(integers)-{1}
    while True:
        pair=next(((a,b,gcd(a,b)) for a,b in combinations(sorted(out),2)
                   if gcd(a,b)>1),None)
        if pair is None:
            return sorted(out)
        a,b,g=pair
        out.difference_update((a,b))
        out.update([g,a//g,b//g])
        out.discard(1)


def exponent(x,b):
    r=0
    while x%b==0:
        x//=b
        r+=1
    return r


def allocate(data):
    """One cut per coprime atom, chosen to maximize the uniform-shape charge."""
    base=atoms(s for row in data for s in row["smith"])
    P=[[1]*len(row["smith"]) for row in data]
    for p in base:
        c=[[exponent(s,p) for s in row["smith"]] for row in data]
        k=max(range(len(c)),key=lambda i:Fraction(sum(c[i]),len(c[i])))
        for j,v in enumerate(c[k]):
            P[k][j]*=p**v
    return P

def root_upper(es,j,precision=64):
    """Rational upper bound for squared singular value j, numbered from 1."""
    r,b = len(es)-1,1<<precision
    lo,hi=0,b*es[1]
    while hi>lo+1:
        m=(lo+hi)//2
        coeff=[sum((-b)**k*es[k]*comb(r-k,i)*m**(r-k-i)
                   for k in range(r-i+1)) for i in range(r+1)]
        # Exact number of roots above m/b by sign variation, since all are real.
        signs=[x>0 for x in coeff if x]
        if sum(x!=y for x,y in zip(signs,signs[1:]))>=j:
            lo=m
        else:
            hi=m
    return Fraction(hi,b)


def upper_power(z,a,d,precision=64):
    """Round z^(a/d) upwards to a dyadic rational by integer comparison."""
    num,den=z.numerator**a,z.denominator**a
    num <<= precision*d
    lo=0
    hi=1<<max(0,(num.bit_length()-den.bit_length()+d)//d)
    while hi**d*den<num:
        hi*=2
    while hi>lo+1:
        m=(hi+lo)//2
        if m**d*den>=num:
            hi=m
        else:
            lo=m
    return Fraction(hi,1<<precision)


def decimal_up(v,digits=10):
    a=-((-v.numerator*10**digits)//v.denominator)
    return str(a//10**digits)+"."+str(a%10**digits).zfill(digits)


def dual_bound(data,weights,anchor,P):
    # Compute rational upper bounds on (sigma/P)^2, using sigma=1 off anchor.
    zs=[[((root_upper(row["es"],j+1) if e==anchor else Fraction(1))/
          (p*p*(row["support_sq"] if j+1==len(row["smith"]) else 1)))
         for j,p in enumerate(P[e])] for e,row in enumerate(data)]
    return dual_from_factors(zs,weights)


def dual_from_factors(zs,weights):
    logs=[[log(a.numerator)-log(a.denominator) for a in u] for u in zs]
    def score(t):
        tot=0.0
        for coeffs,w in zip(logs,weights):
            terms=[a*float(t)/(2*w) for a in coeffs]
            u=max(terms)
            tot+=w*(u+log(sum(exp(x-u) for x in terms)))
        return tot
    # Search only selects a rational argument. Re-evaluate it with integer bounds.
    candidates={Fraction(0)} | {Fraction(a,b) for b in range(1,65) for a in range(1,13)}
    t=min(candidates,key=lambda t:(score(t),t))
    upper=prod(sum(upper_power(z,t.numerator,2*t.denominator*w) for z in row)**w
               for row,w in zip(zs,weights))
    total=sum(weights)
    price=upper_power(upper,1,total)
    return dict(parameter=str(t),exp_price_upper=str(upper),
                normalized_upper_rounded_up=decimal_up(price),
                strictly_below_rank_product=upper<prod(len(s)**w for s,w in zip(zs,weights)))


def stars(d,cuts):
    """Incidences of the unique reduced leaf tree; cuts already point away from 0."""
    sides=[frozenset(s) for s in cuts]
    if len(d)<3 or not {axis({i},d) for i in range(len(d))}.issubset(cuts):
        return None
    internal=[i for i,s in enumerate(sides) if 1<len(s)<len(d)-1]
    vertices=[]
    for i,s in enumerate(sides):
        if len(s)<2:
            continue
        subs=[j for j,t in enumerate(sides) if t<s]
        children=[j for j in subs if not any(sides[j]<sides[k] for k in subs)]
        if len(children)<2 or sum(len(sides[j]) for j in children)!=len(s):
            raise ArithmeticError("Incomplete tree incidence")
        vertices.append([i]+children)
    return vertices,internal


def forest_bound(d,cuts,q,b,support):
    """Uniform shapes only. q_e=d_e^(D/r_e), b_e=B_e^(D/r_e)."""
    tree=stars(d,cuts)
    if tree is None:
        return None
    vertices,internal=tree
    local_q=[lcm(*(q[i] for i in v)) for v in vertices]
    local_b=[min(b[i] for i in v) for v in vertices]
    Q,r=divmod(prod(local_q),prod(q[i] for i in internal))
    B=Fraction(prod(local_b),prod(b[i] for i in internal))
    if r or Q%lcm(*q) or B>min(b):
        raise ArithmeticError("Component refinement consistency failed")
    return dict(vertices=vertices,interior_edges=internal,local_lcm=local_q,
                local_min=local_b,component_lcm=Q,corrected_left=Q**2*support,
                arch_numerator=B.numerator,arch_denominator=B.denominator,
                uniform_obstructed=Q**2*support>B)


def star_tests(graph,d,v,cuts,weights,data,D,arch,dual):
    """Regroup the physical axes at each vertex before applying the height bound."""
    checks=[]
    factors=[[Fraction(1)]*len(u["smith"]) for u in data]
    for c,indices in enumerate(graph["vertices"]):
        # The first edge points toward the parent. Its block lies outside this subtree.
        sides=[set(range(len(d)))-set(cuts[indices[0]])]+[cuts[i] for i in indices[1:]]
        rows=[dict(data[i],support_sq=side_volume(d,v,s,len(data[i]["smith"])))
              for s,i in zip(sides,indices)]
        volume=prod(row["support_sq"]**(D//len(row["smith"])) for row in rows)
        left=graph["local_lcm"][c]**2*volume
        right=graph["local_min"][c]
        item=dict(support_sq=[row["support_sq"] for row in rows],
                  corrected_left=left,arch_min=right,uniform_obstructed=left>right)
        if dual:
            anchor=min(indices,key=arch.__getitem__)
            P=allocate(rows)
            item.update(reference_edge=anchor,allocated_factors=P)
            zs=[]
            for i,row,pp in zip(indices,rows,P):
                zs.append([((root_upper(row["es"],j+1) if i==anchor else Fraction(1))/
                            (p*p*(row["support_sq"] if j==len(pp)-1 else 1)))
                           for j,p in enumerate(pp)])
                factors[i]=[x*y for x,y in zip(factors[i],zs[-1])]
            if left>right:
                single=[[Fraction(1)]*len(u["smith"]) for u in data]
                for i,z in zip(indices,zs):
                    single[i]=z
                item["dual"]=dual_from_factors(single,weights)
        checks.append(item)
    prod_ratio=prod(Fraction(t["corrected_left"],t["arch_min"]) for t in checks)
    if prod_ratio!=Fraction(graph["corrected_left"]*graph["arch_denominator"],graph["arch_numerator"]):
        raise ArithmeticError("Star and component bounds disagree")
    graph["star_checks"]=checks
    graph["any_star_obstructed"]=any(t["uniform_obstructed"] for t in checks)
    if dual:
        graph["summed_dual"]=dual_from_factors(factors,weights)


def bound(obj,dual=True):
    d,v,cuts,weights=read(obj)
    data=[]
    for s in cuts:
        a=flatten(d,v,s)
        u=smith(a)
        es=gram_coeff(a)
        if len(u)+1!=len(es) or es[-1]%(prod(u)**2):
            raise ArithmeticError("Rank or determinant discrepancy")
        leaves=[i for i in range(len(d)) if axis({i},d)==s]
        support=prod(support_volume(d,v,i,len(u)) for i in leaves)
        data.append(dict(cut=list(s),smith=u,d=prod(u),es=es,support_sq=support))
    ranks=[len(row["smith"]) for row in data]
    D=lcm(*ranks)
    q=[row["d"]**(D//r) for row,r in zip(data,ranks)]
    Q=lcm(*q)
    G=prod(row["support_sq"]**(D//r) for row,r in zip(data,ranks))
    arch=[row["es"][-1]**(D//r) for row,r in zip(data,ranks)]
    anchor=min(range(len(cuts)),key=arch.__getitem__)
    output=dict(cuts=data,lengths=weights,norm_sq=data[0]["es"][1],D=D,Q=Q,
                Q_squared=Q**2,arch_min=arch[anchor],reference_cut=data[anchor]["cut"],
                support_factor=G,corrected_left=Q**2*G,
                uniform_obstructed=Q**2*G>arch[anchor],
                rank_product=prod(r**w for r,w in zip(ranks,weights)))
    enhanced=forest_bound(d,cuts,q,arch,G)
    if enhanced:
        star_tests(enhanced,d,v,cuts,weights,data,D,arch,dual)
        output["forest"]=enhanced
        output["uniform_obstructed"]=enhanced["any_star_obstructed"]
    if dual:
        P=allocate(data)
        if prod(prod(row)**(D//r) for row,r in zip(P,ranks))!=Q:
            raise ArithmeticError("Inconsistent local allocation")
        output["allocated_factors"]=P
        output["dual"]=dual_bound(data,weights,anchor,P)
        options={"global":output["dual"]}
        if enhanced:
            options["sum_of_stars"]=enhanced["summed_dual"]
            for i,test in enumerate(enhanced["star_checks"]):
                if "dual" in test:
                    options[f"star_{i}"]=test["dual"]
        best=min(options,key=lambda k:Fraction(options[k]["exp_price_upper"]))
        output["best_dual"]=dict(options[best],source=best)
    return output


def support_bound(a, support, lengths):
    """Evaluate the entropy bound with exact rational monomials.
    If g is the common spacing and k the lcm of the edge lengths, use
    z = y^(k/g). The constant term must cancel using the support minimum.
    """
    c=[min(u) for u in a]
    g=gcd(*(x-z for z,u in zip(c,a) for x in u))
    m=min(sum(u[j] for u,j in zip(a,w)) for w,x in support)
    k=lcm(*lengths)
    if g<=0 or (m-sum(c))%g:
        raise ArithmeticError("Inconsistent weight lattice")
    def price(y):
        return prod(sum(y**(((t-v)//g)*(k//r)) for t in row)**r
                    for row,v,r in zip(a,c,lengths))/y**(((m-sum(c))//g)*k)
    ys={Fraction(p,q) for q in range(1,10) for p in range(q,20)}
    u,y=min((price(y),y) for y in ys)
    return dict(m=m,spacing=g,length_lcm=k,y=str(y),exp_price_upper=str(u),
                normalized_upper_rounded_up=decimal_up(upper_power(u,1,sum(lengths))))


def support_test(obj,radius,dual=True):
    """Small bounded search for a destabilizing diagonal one-parameter subgroup.
    Only for a single star in full support dimensions. No search over bases.
    """
    d,v,cuts,weights=read(obj)
    full={axis({i},d) for i in range(len(d))}
    if set(cuts)!=full or len(d)<3:
        raise ValueError("Support search expects one star with all singleton cuts")
    if any(len(smith(flatten(d,v,(i,))))!=dim for i,dim in enumerate(d)):
        raise ValueError("Compress to full singleton ranks before support search")
    if radius<1:
        raise ValueError("The search radius must be positive")
    support=[(w,x) for w,x in zip(product(*(range(q) for q in d)),v) if x]
    def rows(q):
        for a in product(range(-radius,radius+1),repeat=q-1):
            if abs(sum(a))<=radius:
                yield (*a,-sum(a))
    a=next((a for a in product(*(rows(q) for q in d))
            if all(sum(u[j] for u,j in zip(a,w))>0 for w,x in support)),None)
    if a is None:
        return {"status":"inconclusive","searched_radius":radius}
    ps=[]
    p=2
    while len(ps)<len(d):
        if all(p%q for q in ps):
            ps.append(p)
        p+=1
    b=[max(u) for u in a]
    B=(isqrt(sum(x*x for x in v))+1)*prod(p**m for p,m in zip(ps,b))
    def scale(p):
        s=1
        while s*p<=B:
            s*=p
        return s
    scales=[scale(p) for p in ps]
    factors=[[s**(m-t) for t in u] for u,s,m in zip(a,scales,b)]
    y=[x*prod(f[j] for f,j in zip(factors,w))
       for w,x in zip(product(*(range(q) for q in d)),v)]
    proof=bound(dict(dims=d,values=y,cuts=cuts,lengths=weights),dual)
    if not proof["uniform_obstructed"]:
        raise ArithmeticError("Destabilizing witness failed its arithmetic recheck")
    result=dict(status="obstructed",weights=a,scales=scales,diagonal=factors,
                transformed_values=y,arithmetic_recheck=proof)
    if dual:
        bycut=dict(zip(cuts,weights))
        lengths=[bycut[axis({i},d)] for i in range(len(d))]
        result["limiting_bound"]=support_bound(a,support,lengths)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--rank-only",action="store_true",help="skip the optional entropy bound")
    parser.add_argument("--support-radius",type=int,
                        help="search bounded weight vectors in the given star basis")
    args=parser.parse_args()
    try:
        obj=json.loads(args.file.read_text(encoding="utf-8-sig"))
        output=bound(obj,dual=not args.rank_only)
        if args.support_radius is not None:
            output["support"]=support_test(obj,args.support_radius,not args.rank_only)
    except (OSError,KeyError,ValueError,TypeError) as err:
        parser.error(str(err))
    print(json.dumps(output,ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
