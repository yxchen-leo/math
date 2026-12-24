"""Exact, deterministic regression tests for the trivalent rank-two calculations.

Run with Python 3.10+ (no external libraries). Do not use -O.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import prod, comb, factorial, gcd, lcm
from pathlib import Path
import json
import random

from binary_tree import cayley, homogeneous, invariant
from tree_bound import read, flatten

if not __debug__:
    raise RuntimeError("Run without -O so assertions are checked")

base=Path(__file__).resolve().parent/"examples"
rng=random.Random(874153)


def example(name):
    return json.loads((base/(name+".json")).read_text(encoding="utf-8-sig"))


def formula(c):
    # Cayley's sixteen signed monomials, grouped as in the three-tangle.
    a,b,c,d,e,f,g,h=c
    products=[a*h,b*g,c*f,d*e]
    return (sum(x*x for x in products) - 2*sum(x*y for x,y in combinations(products,2))
            +4*(a*d*f*g+h*e*c*b))


def flat(c):
    return [[[c[4*i+2*j+k] for k in range(2)] for j in range(2)] for i in range(2)]


def minors2(a):
    return [x*w-y*z for r,s in combinations(a,2)
            for (x,y),(z,w) in combinations(zip(r,s),2)]


def explicit_bounds(obj,r):
    d,v,cuts,_=read(obj)
    qs,bs=[],[]
    for s,row in zip(cuts,r["checks"],strict=True):
        u=minors2(flatten(d,v,s))
        qs.append(gcd(*u))
        bs.append(sum(x*x for x in u))
        assert qs[-1]>0 and row["d"]==qs[-1] and row["B"]==bs[-1]
        assert row["d"]**2*prod(y["delta"] for y in row["local"])==r["delta"]
        assert all(abs(F(y["orth"]))<=1 for y in row["local"])
        assert sum(not y["delta"] for y in row["local"])==r["W_vertices"]
    assert lcm(*qs)**2==r["lcm_squared"]
    assert abs(r["delta"])*prod(r["support_sq"])<=min(bs)
    assert max(bs)*4<=sum(x*x for x in v)**2


def direct_chain(cores):
    # Build a chain from prescribed cores, with left/right bond indices
    # at the first/last positions of an interior core. No support bases used.
    m=len(cores)+2
    cuts=[[i] for i in range(m)]+[list(range(i)) for i in range(2,m-1)]
    v=[]
    for w in product(range(2),repeat=m):
        u=[cores[0][4*w[0]+2*w[1]+j] for j in range(2)]
        for i,c in enumerate(cores[1:-1],start=2):
            u=[sum(u[a]*c[4*a+2*w[i]+j] for a in range(2)) for j in range(2)]
        v.append(sum(u[a]*cores[-1][4*a+2*w[-2]+w[-1]] for a in range(2)))
    return {"dims":[2]*m,"cuts":cuts,"values":v}


def transform(obj,gs):
    d=obj["dims"]
    v=obj["values"]
    assert all(x==2 for x in d)
    for i,g in enumerate(gs):
        step=prod(d[i+1:])
        v=[sum(g[(j//step)%2][b]*v[j+(b-(j//step)%2)*step] for b in range(2))
           for j in range(len(v))]
    return dict(obj,values=v)


def random_gl():
    while True:
        a=[rng.randint(-3,3) for _ in range(4)]
        if a[0]*a[3]!=a[1]*a[2]:
            return (a[:2],a[2:])


def permute(obj):
    m=len(obj["dims"])
    order=list(range(m))
    rng.shuffle(order)
    axes={old:new for new,old in enumerate(order)}
    dims=[obj["dims"][i] for i in order]
    v=[]
    for x in product(*(range(k) for k in dims)):
        pos=0
        for i,d in enumerate(obj["dims"]):
            pos=d*pos+x[axes[i]]
        v.append(obj["values"][pos])
    out=[]
    for s,w in zip(obj["cuts"],obj.get("lengths",[1]*len(obj["cuts"])),strict=True):
        part=set(s) if rng.getrandbits(1) else set(range(m))-set(s)
        cut=[axes[i] for i in part]
        rng.shuffle(cut)
        out.append((cut,w))
    rng.shuffle(out)
    return dict(dims=dims,values=v,cuts=[s for s,_ in out],lengths=[w for _,w in out])


def core_checks():
    for a in product((-1,0,1),repeat=8):
        z=formula(a)
        assert cayley(flat(a))==z
        p,q=a[:4],a[4:]
        gram=sum(x*x for x in p)*sum(x*x for x in q)-sum(x*y for x,y in zip(p,q))**2
        assert abs(z)<=gram
    print("PASS 6561 local cubes: independent Cayley expansion and Gram inequality")
    count=0
    for m,n in ((3,40),(4,50),(5,18),(6,10)):
        for _ in range(n):
            cores=[]
            while len(cores)<m-2:
                c=[rng.randint(-3,3) for i in range(8)]
                if formula(c):
                    cores.append(c)
            target=prod(map(formula,cores))
            if m==3:
                t=dict(dims=[2]*3,values=cores[0],cuts=[[0],[1],[2]])
            else:
                t=direct_chain(cores)
            r=invariant(t)
            assert r["delta"]==target and r["full_tree_price"]
            explicit_bounds(t,r)
            gs=[random_gl() for _ in range(m)]
            ratio=prod((g[0][0]*g[1][1]-g[1][0]*g[0][1])**2 for g in gs)
            s=permute(transform(t,gs))
            r=invariant(s)
            assert r["delta"]==target*ratio
            explicit_bounds(s,r)
            count+=1
    print(f"PASS {count} nondegenerate networks, {2*count} tensors after GL and leaf permutations")
    obj=example("tall_w")
    r=invariant(obj)
    assert r["delta"]==0 and r["support_sq"]==[5]*3 and r["W_vertices"]==1
    explicit_bounds(obj,r)
    # Primitive two-plane generated by (1,0,0) and (0,2,1) has squared volume 5.
    for sizes in ([3,3,3],[7,2,2],[2,3,4,2]):
        m=len(sizes)
        v=[]
        for word in product(*(range(k) for k in sizes)):
            v.append(3*int(not any(word))+7*prod(
                (int(j==1) if d==2 else 2*int(j==1)+int(j==2)) for j,d in zip(word,sizes)))
        obj=dict(dims=sizes,values=v,cuts=[[i] for i in range(m)]+([[0,1]] if m==4 else []))
        r=invariant(obj)
        assert r["delta"]==21**2 and r["support_sq"]==[5 if d>2 else 1 for d in sizes]
        explicit_bounds(obj,r)
    print("PASS rectangular physical spaces, saturated leaf volumes, unequal orientations")


def six(v):
    # Compute the coefficient against four explicit highest-weight vectors
    # after the S6 character projector [4,2] on the central edge.
    # Left leaves: k=2 each. Right leaves: k=3 each.
    def sign(word,pairs):
        if sum(word)!=len(pairs):
            return 0
        return prod(word[j]-word[i] for i,j in pairs)
    first=((0,1),(2,3))
    second=((0,1),(4,5))
    right=((0,1),(2,4),(3,5))
    a=defaultdict(int)
    support=[j for j,u in enumerate(v) if u]
    for w in product(support,repeat=6):
        u=sign([i>>3 for i in w],first)
        if not u:
            continue
        z=sign([(i>>2)&1 for i in w],second)
        if z:
            a[tuple(i&3 for i in w)]+=u*z*prod(v[i] for i in w)
    ans=0
    for pi in permutations(range(6)):
        fixed=sum(i==p for i,p in enumerate(pi))
        cycles2=sum(p>i and pi[p]==i for i,p in enumerate(pi))
        chi=comb(fixed,2)+cycles2-fixed
        if chi:
            for word,coef in a.items():
                if coef:
                    ans+=chi*coef*sign([word[i]>>1 for i in pi],right)*sign(
                        [word[i]&1 for i in pi],right)
    return F(ans*9,factorial(6))


def exceptional():
    p=example("eight")
    h=homogeneous(p)
    poly=[16]
    for a in range(1,9):
        poly=[b-a*c for b,c in zip([0]+poly,poly+[0])]
    assert list(map(F,h["coefficients_low_to_high"]))==poly and h["degree"]==8
    assert h["order_at_infinity"]==0
    for t in range(-3,13):
        v=[sum(u*t**i for i,u in enumerate(row)) for row in zip(*p["coefficients"])]
        obj=dict(dims=p["dims"],values=v,cuts=p["cuts"])
        r=invariant(obj)
        assert r["delta"]==16*prod(t-a for a in range(1,9))
        explicit_bounds(obj,r)
        if not t:
            assert r["delta"]==645120 and r["lcm_squared"]==4
        if 1<=t<=8:
            assert r["W_vertices"]==1
            profile=r["one_W"]
            assert profile["branch_weights"]==[1,1,1] and profile["free_weight"]==2
            low,high=map(F,profile["normalized_interval"])
            assert low**5<27<high**5 and high-low<=F(1,10**12)
    # The rank-one fibers at [0:1] and [1:0] must both have multiplicity two.
    diag=dict(dims=[2]*3,coefficients=[[1]+[0]*7,[0]*7+[1]])
    r=homogeneous(diag)
    assert r["order_at_infinity"]==2 and list(map(F,r["coefficients_low_to_high"]))==[0,0,1,0,0]
    # Zero fiber of the tensor, and family identically in the discriminant.
    c=[1]+[0]*6+[1]
    h=homogeneous(dict(dims=[2]*3,coefficients=[[0]*8,c]))
    assert list(map(F,h["coefficients_low_to_high"]))==[0,0,0,0,1]
    assert homogeneous(dict(dims=[2]*3,coefficients=[example("plain_w")["values"]]))["delta_identically_zero"]
    print(f"PASS degree 8, leading 16 constant {poly[0]}, eight exceptional full-rank fibers")
    print("PASS rank drops at zero and infinity, base point of order four, identically zero discriminant")
    x=six(example("open")["values"])
    y=six(example("aligned")["values"])
    assert x and not y,(x,y)
    print(f"PASS S6 projector [4,2], leaf tests [4,2],[4,2],[3,3],[3,3]: open={x}, aligned={y}")


def profiles():
    cases={"aligned":("one_W","1.91376398654"),"open":("one_W","1.93318204493"),
           "ww_zero":("two_W","1.80128005136"),"ww_nonzero":("two_W","1.89985870787")}
    for name,(key,start) in cases.items():
        obj=example(name)
        res=invariant(obj)[key]
        lo,hi=map(F,res["normalized_interval"])
        assert F(start)-F(1,10**11)<lo<hi<F(start)+F(1,10**11)
        if name=="ww_zero":
            assert res["crossing_rank"]==2 and lo**5<F(512,27)<hi**5
        elif name=="ww_nonzero":
            assert res["crossing_rank"]==4
            # t is the center mass. The weighted value for unit lengths
            # is 16/((1-t)^3*(1+t)^2) by the stationarity equation.
            a,b=F(0),F(1,2)
            for _ in range(90):
                t=(a+b)/2
                if (1-t)**3>t*(1+t)**2:
                    a=t
                else:
                    b=t
            assert lo**5<16/((1-a)**3*(1+b)**2)<=16/((1-b)**3*(1+a)**2)<hi**5
        elif name=="aligned":
            assert res["branch_weights"]==[1,1,3] and not res["free_weight"]
        else:
            assert lo**5<27<hi**5
        for lens in ([1,1,1,1,1],[1,2,3,2,1]):
            t=dict(obj,lengths=lens)
            a,b=map(F,invariant(t)[key]["normalized_interval"])
            for _ in range(4):
                gt=permute(transform(t,[random_gl() for i in range(4)]))
                s=invariant(gt)
                x,y=map(F,s[key]["normalized_interval"])
                assert max(x,a)<=min(y,b)
                explicit_bounds(gt,s)
        print(f"PASS {name}: {lo} .. {hi}, leaf changes and unequal lengths")
    # A longer chain lets the mark reach two more vertices, or stop part-way.
    w=[0,1,1,0,1,0,0,0]
    g=[1,0,0,0,0,0,0,1]
    stop=[1,0,0,1,0,0,0,1]
    for i in range(4):
        gs=[g]*3
        if i<3:
            gs[i]=stop
        t=direct_chain([w,*gs])
        r=invariant(permute(transform(t,[random_gl() for i in range(6)])))
        one=r["one_W"]
        assert one["branch_weights"]==[1,1,1+2*i] and one["free_weight"]==6-2*i
    # Relabeling all leaves and reversing any cut leaves the classifier unchanged.
    for m in (5,6,7):
        t=direct_chain([g]*(m-2))
        t["values"]=[int(i.bit_count()==1) for i in range(2**m)]
        assert invariant(permute(t))["W_vertices"]==m-2
    print("PASS 6-leaf propagation: 0/1/2/3 steps before stopping, and W5, W6, W7")


def failure_checks():
    a=example("open")
    b=example("eight")
    cases=[(invariant,example("crossing")),
           (invariant,dict(a,cuts=a["cuts"][:4])),
           (invariant,dict(a,values=[1]*16)),
           (invariant,dict(a,values=[int(i==j) for i,j in product(range(4),repeat=2)])),
           (invariant,dict(a,lengths=[1,0,1,1,1])),
           (homogeneous,dict(b,dims=[2,2,3,2])),
           (homogeneous,dict(b,coefficients=[[int(i==j) for i,j in product(range(4),repeat=2)]])),
           (homogeneous,dict(b,coefficients=[[1]*15]))]
    for f,obj in cases:
        try:
            f(obj)
        except ValueError:
            continue
        raise AssertionError("Malformed or out-of-scope tensor accepted")
    print(f"PASS {len(cases)} negative tests for malformed trees, ranks, dimensions and weights")


if __name__=="__main__":
    core_checks()
    exceptional()
    profiles()
    failure_checks()
