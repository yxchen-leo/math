"""Check sharp spectral-loss families and synchronized degenerations. Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, islice
from math import prod
from check_geometry import binary_trees
from check_binary import example
from check_forest import sides
from check_polynomial import mul, interpolate
from binary_tree import invariant, homogeneous, two_w_interval, spectrum_interval

if not __debug__:
    raise RuntimeError("Run without -O")


def polynomial(lo,hi):
    return prod_poly([(-i,1) for i in range(lo,hi+1)])


def prod_poly(rows):
    a=(1,)
    for b in rows:
        a=mul(a,b)
    return a


def family(d,paired):
    q=[polynomial(i*d+1,(i+1)*d) for i in range(4)]
    def value(x):
        def row(t):
            return sum(y*x**i for i,y in enumerate(t))
        if paired:
            u=[1,0,0,1]
            v=[0,row(q[0]),row(q[1]),0]
            return [a*f-b*e for a,b in zip(u,v) for e,f in zip(u,v)]
        return [row(q[i]) if j==3*((i%2)^(i//2)) else 0
                for i in range(4) for j in range(4)]
    samples=[value(x) for x in range(d+1)]
    coefficients=[]
    for v in zip(*samples):
        z=interpolate(v)
        assert all(x.denominator==1 for x in z)
        coefficients.append(list(map(int,z))+[0]*(d+1-len(z)))
    data=dict(dims=[2]*4,cuts=[[i] for i in range(4)]+[[0,1]],
              coefficients=[list(row) for row in zip(*coefficients)])
    if not paired:
        data["lengths"]=[2,2,1,1,1]
    if (d,paired) in ((1,False),(2,True)):
        assert data==example("paired_loss" if paired else "left_loss")
    h=homogeneous(data)
    f=polynomial(1,(2 if paired else 4)*d)
    correct=mul((16,),mul(f,f)) if paired else mul((4,),f)
    assert list(map(F,h["coefficients_low_to_high"]))==list(correct)
    assert h["order_at_infinity"]==0
    t={k:v for k,v in data.items() if k!="coefficients"}
    for x in range(1,(2 if paired else 4)*d+1):
        z=invariant(dict(t,values=value(x)))
        if paired:
            assert z["W_vertices"]==2 and not z["two_W"]["nonzero_pairing"]
            assert z["two_W"]["crossing_rank"]==2
        else:
            assert z["W_vertices"]==1 and z["one_W"]["free_weight"]==0
            assert z["one_W"]["branch_weights"]==[2,2,3]
    return (2 if paired else 4)*d


def patterns():
    n=sum(family(d,pair) for d in [1,2,3,4,5] for pair in [False,True])
    print("PASS families of every degree 1..5, single and paired special points:",n)
    for q in (1,2):
        a,b=map(F,spectrum_interval([q,q,3],0)["normalized_interval"])
        c,d=map(F,spectrum_interval([1,1,2*q+1],0)["normalized_interval"])
        u,v=map(F,two_w_interval([q,q],[1,1],1,False)["normalized_interval"])
        if q==1:
            assert (a,b)==(c,d) and a*a>2*v
        else:
            assert b<c and b*b<2*u
    print("PASS sharp worst type switches from paired W to one aligned W when two edges double")


def synchronous(m,edges):
    # Assign edge colors recursively. Incidences of an interior edge are
    # glued by exchanging its two bits, independently of all physical bases.
    g=defaultdict(list)
    for a,b in edges:
        g[a].append(b)
        g[b].append(a)
    color={}
    def paint(v,parent):
        colors=iter(c for c in range(3) if c!=color.get((v,parent)))
        for u in g[v]:
            if u==parent:
                continue
            color[v,u]=color[u,v]=next(colors)
            if u<0:
                paint(u,v)
    paint(-1,None)
    assert all({color[v,u] for u in ns}=={0,1,2} for v,ns in g.items() if v<0)
    cuts=sides(m,edges)
    def scalar(x,word):
        def visit(v,pa):
            if v>=0:
                return word[v],1
            bits=[0,0,0]
            coeff=1
            for u in g[v]:
                if u==pa:
                    continue
                bit,fac=visit(u,v)
                bits[color[v,u]]=1-bit if u<0 else bit
                coeff*=fac
            inp=sum(bits)%2
            if pa is None:
                if inp:
                    return 0,0
            else:
                bits[color[v,pa]]=inp
            return inp,coeff*(x-1-2*bits[0]-bits[1])
        return visit(-1,None)[1]
    for x in range(5):
        values=[scalar(x,w) for w in product(range(2),repeat=m)]
        obj=dict(dims=[2]*m,values=values,cuts=cuts)
        z=invariant(obj)
        assert z["delta"]==(4*prod(x-j for j in range(1,5)))**(m-2)
        if x:
            assert z["W_vertices"]==m-2
            support={j for j,v in enumerate(values) if v}
            assert len(support)==m
            assert any(support=={center^(1<<i) for i in range(m)} for center in range(2**m))


def graphic_example():
    count=0
    for a,b,c in product(range(4),repeat=3):
        p=3
        v=[0]*16
        v[0],v[5],v[7],v[13],v[15]=1,p**c,p**(c+b),p**(c+a),p**(c+a+b)
        z=invariant(dict(dims=[2]*4,cuts=[[0],[1],[2],[3],[0,1]],values=v))
        assert [row["d"] for row in z["checks"]]==[p**i for i in [a+c,c,b+c,c,c]]
        assert z["delta"]==z["forest"]["component_lcm"]**2==p**(2*(a+b+c))
        assert z["lcm_squared"]==p**(2*(max(a,b)+c))
        count+=1
    print("PASS all",count,"height profiles in the four-leaf illustration at p=3")


if __name__=="__main__":
    patterns()
    n=0
    for m in range(3,8):
        for edges in islice(binary_trees(m),8):
            synchronous(m,edges)
            n+=1
    print("PASS",n,"trees up to 7 leaves, synchronized roots all equivalent to W_m after local rescaling")
    graphic_example()
