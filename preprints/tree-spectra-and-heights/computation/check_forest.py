"""Exact checks for the component formula and local arithmetic tests."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod
from random import Random

from check_binary import example, permute, direct_chain, transform, random_gl
from check_geometry import binary_trees
from check_shapes import joint
from binary_tree import invariant, homogeneous
from check_polynomial import minors
from tree_bound import forest_bound, stars, bound

if not __debug__:
    raise RuntimeError("Run without -O")
rng=Random(110391)


def components(edges,mask):
    # Direct union of the retained edge endpoints. No vertex-height formula.
    parts=[]
    for j,(x,y) in enumerate(edges):
        if (mask>>j)&1:
            joined={x,y}
            rest=[]
            for s in parts:
                if s&joined:
                    joined.update(s)
                else:
                    rest.append(s)
            parts=rest+[joined]
    return len(parts)


def sides(m,edges):
    graph=defaultdict(list)
    for i,(x,y) in enumerate(edges):
        graph[x].append((i,y))
        graph[y].append((i,x))
    out=[None]*len(edges)
    def walk(x,parent):
        labels=set() if x<0 else {x}
        for j,y in graph[x]:
            if y!=parent:
                z=walk(y,x)
                out[j]=tuple(sorted(z))
                labels.update(z)
        return labels
    assert walk(0,None)==set(range(m))
    return out


def combinatorics():
    total=patterns=0
    for n in range(3,9):
        for edges in binary_trees(n):
            d=[2]*n
            cuts=sides(n,edges)
            vs,inside=stars(d,cuts)
            assert sorted(inside)==[i for i,(x,y) in enumerate(edges) if x<0 and y<0]
            actual={frozenset(j for j,e in enumerate(edges) if x in e) for x in range(2-n,0)}
            assert set(map(frozenset,vs))==actual
            if n<=6:
                for mask in range(1<<len(edges)):
                    a=sum(any((mask>>j)&1 for j in v) for v in vs)
                    b=sum((mask>>j)&1 for j in inside)
                    assert a-b==components(edges,mask)
                    patterns+=1
            aa=[[rng.randrange(5) for _ in edges] for _ in range(2)]
            qs=[2**a*3**b for a,b in zip(*aa)]
            bs=[rng.randint(1,120) for _ in edges]
            z=forest_bound(d,cuts,qs,bs,1)
            def height(a):
                return sum(components(edges,sum(1<<i for i,x in enumerate(a) if x>=j))
                           for j in range(1,5))
            assert z["component_lcm"]==2**height(aa[0])*3**height(aa[1])
            assert Fraction(z["arch_numerator"],z["arch_denominator"])<=min(bs)
            total+=1
    print(f"PASS {total} labeled trivalent trees, 3 to 8 leaves, two primes with four layers")
    print(f"PASS {patterns} exhaustive retained-edge subsets through 6 leaves")


def separated(s,p,a,N,r=2):
    # At least one clean column in each cherry. This also works with r>2.
    assert s>=2 and len(a)==len(N)==s and all(gcd(p,n)==1 for n in N)
    m=2*s
    cuts=[[i] for i in range(m)]
    if s==2:
        cuts.append([0,1])
    else:
        cuts.extend([[2*i,2*i+1] for i in range(s)])
        cuts.extend([list(range(2*i)) for i in range(2,s-1)])
    assert len(cuts)==2*m-3
    d=[r]*m
    def val(w):
        j=w[1]
        if any(z!=j for z in w[1::2]):
            return 0
        if j!=1:
            return int(all(z==j for z in w[::2]))
        return prod(n*int(z==0)+p**k*int(z==1) for z,k,n in zip(w[::2],a,N))
    obj=dict(dims=d,cuts=cuts,values=[val(w) for w in product(range(r),repeat=m)])
    z=bound(permute(obj),False)
    y=z["forest"]
    assert not z["uniform_obstructed"] and all(len(row["smith"])==r for row in z["cuts"])
    assert z["Q"]==p**max(a) and y["component_lcm"]==p**sum(a)
    assert y["arch_numerator"]==y["corrected_left"]==p**(2*sum(a))
    assert y["arch_denominator"]==1
    if r==2:
        x=invariant(permute(obj))
        assert x["delta"]==y["corrected_left"]
        assert x["vertex_residual"]==[1]*(m-2)


def sharp_and_obstruction():
    for p in (2,3,5):
        for s in (2,3,4):
            separated(s,p,[i+1 for i in range(s)],[p**(j+1)+1 for j in range(s)])
        separated(2,p,[3,2],[p+1,p*p+1],3)
    t=example("separated")
    h=bound(t)
    forest=h["forest"]
    assert (h["Q_squared"],h["arch_min"])==(9,981)
    assert forest["corrected_left"]==forest["arch_numerator"]==81
    print("PASS separated cherries, 12 examples of ranks 2 and 3; 9 <= 981 sharpens to 81 = 81")
    t=example("local_w")
    h=bound(t)
    g=h["forest"]
    assert h["corrected_left"]==36 and h["arch_min"]==169
    assert not g["uniform_obstructed"] and h["uniform_obstructed"]
    assert [y["corrected_left"] for y in g["star_checks"]]==[468,13]
    assert h["best_dual"]["source"]=="star_0"
    assert 27<=Fraction(h["best_dual"]["exp_price_upper"])<32
    assert invariant(t)["one_W"]["free_weight"]==2
    print("PASS local obstruction 468 > 169 missed by both aggregate tests; upper",
          h["best_dual"]["normalized_upper_rounded_up"])
    # A direct nonzero 2-copy projection for the nonuniform counterexample.
    for p in (2,3,5,7):
        t=[1]+[0]*14+[p]
        goal=((1,1),)*4+((2,),)
        assert any(shape==goal and v for shape,v in joint(t,[1,2,4,8,3],2,[2]*5))
    print("PASS four nonuniform counterexamples: all leaf signs and central trivial representation")


def star_polytope():
    # For the point P_ij test a^2 G_i G_j <= largest squared singular value of
    # the remaining axis, squared once again. Compare radicals by squaring.
    tests=0
    for j in range(135):
        if j%2==0:
            left=[0,3,5,0,2,0,0,0]
        else:
            left=[1,0,0,0,0,0,0,1]
        right=[rng.randrange(-3,4) for i in range(8)]
        obj=direct_chain([left,right])
        obj=permute(transform(obj,[random_gl() for _ in range(4)]))
        z=bound(obj,False)
        g=z["forest"]
        if any(len(y["smith"])!=2 for y in z["cuts"]):
            continue
        for ids,st in zip(g["vertices"],g["star_checks"]):
            rows=[z["cuts"][i] for i in ids]
            for k in range(3):
                i,h=(k+1)%3,(k+2)%3
                a=lcm(rows[i]["d"],rows[h]["d"])
                X=a*a*st["support_sq"][i]*st["support_sq"][h]
                assert X<=min(rows[i]["es"][-1],rows[h]["es"][-1])
                _,u,v=rows[k]["es"]
                # Largest squared singular value (u+sqrt(u^2-4v))/2.
                assert 2*(X+v)<=u*u or (2*(X+v)-u*u)**2<=u*u*(u*u-4*v)
                tests+=1
    assert tests>=700
    print(f"PASS {tests} two-uniform-one-trivial endpoints, exact radical comparisons")


def projective_example():
    obj=example("separated_curve")
    def t(x):
        return [sum(a*x**j for j,a in enumerate(v)) for v in zip(*obj["coefficients"])]
    data=[minors(t,2,mask)[0][-1] for mask in (8,4,2,1,12)]
    orders=[next(i for i,c in enumerate(a.p) if c) for a in data]
    infinity=[a.y for a in data]
    assert orders==[1,0,1,0,0] and infinity==[2]*5
    assert all(x+y==a.degree() for x,y,a in zip(orders,infinity,data))
    h=homogeneous(obj)
    assert list(map(Fraction,h["coefficients_low_to_high"]))==[0]*4+[1]+[0]*4
    assert h["order_at_infinity"]==4
    print("PASS projective example: X^4 Y^4, orders at 0",orders,"at infinity",infinity)


if __name__=="__main__":
    combinatorics()
    sharp_and_obstruction()
    star_polytope()
    projective_example()
