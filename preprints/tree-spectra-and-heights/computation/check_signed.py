"""Exact tests for signed W/GHZ supports and the one-centre theorem."""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb, prod
from collections import defaultdict
from check_reduction import shapes
from check_forest import sides
from check_binary import example
from binary_tree import invariant
import signed_tree as st
import tree_loss as tl


def split_tests():
    count=0
    for n in range(1,11):
        # 0 = vacuum, 1 and 2 send the excitation to the first and second leg.
        sums=defaultdict(int)
        for a in product(range(3),repeat=n):
            w=n-a.count(0)
            b=a.count(2)
            for k in range(b,min(w,n-w)+1):
                k1=k-b
                c=1
                for j in range(k):
                    l,r=a[2*j:2*j+2]
                    side=1 if j<k1 else 2
                    c*=(int(l!=0)-int(r!=0))*(int(l==side)-int(r==side))
                    if not c:
                        break
                sums[k,k1,w]+=c
        for k in range(n//2+1):
            for k1 in range(k+1):
                for w in range(k,n-k+1):
                    assert sums[k,k1,w]==2**k*comb(n-2*k,w-k)
                    count+=1
    print(f"PASS {count} full input-weight pair tests, using all ternary words through degree 10")


def configurations(g,W,flips):
    inner=sorted(v for v in g if v>=0)
    out={}
    possibilities=[[(1,0,0),(0,1,0),(0,0,1)] if i in W else [(0,0,0),(1,1,1)]
                   for i in inner]
    for labels in product(*possibilities):
        z={(v,w):b for v,bits in zip(inner,labels) for w,b in zip(sorted(g[v]),bits)}
        if any((z[i,j]^z[j,i])!=int((i,j) in flips) for i,j in st.inside(g)):
            continue
        key=tuple(z[next(iter(g[v])),v] for v in sorted(g,reverse=True) if v<0)
        assert key not in out
        out[key]=z
    assert out
    return out


def check_planes(g,W,flips):
    root,W,rows,seed=st.model(g,W,flips)
    cfg=configurations(g,W,flips)
    p=st.evaluate(rows,seed)
    lo,hi=st.bounds(root,W,rows,seed)
    cost=[]
    weights=[]
    for z in cfg.values():
        value=F(1)
        prob=F(1)
        for q,(v,u,w,flip,_) in zip(p,rows):
            value*=((q if z[v,u] else 1-q)**(-w))
        cost.append(value)
        # Probabilities use the rooted Markov law. Parent marginals are divided once.
        marginal={}
        for q,(v,u,w,flip,_) in zip(p,rows):
            marginal[v,u]=q
            if u>=0:
                marginal[u,v]=1-q if flip else q
                prob/=q if z[v,u] else 1-q
        for v in sorted(g):
            if v<0:
                continue
            if v in W:
                prob*=next(marginal[v,u] for u in g[v] if z[v,u])
            else:
                u=next(iter(g[v]))
                q=marginal[v,u]
                prob*=q if z[v,u] else 1-q
        weights.append(prob)
    assert (min(cost),max(cost))==(lo,hi) and sum(weights)==1
    for q,(v,u,w,flip,_) in zip(p,rows):
        assert sum(a*z[v,u] for a,z in zip(weights,cfg.values()))==q
    return len(cfg)


def support_tests():
    count=words=0
    for m,edges in shapes(6):
        obj=dict(leaves=m,cuts=sides(m,edges),lengths=[1+(j*5)%7 for j in range(2*m-3)])
        g,_,_=tl.graph(obj)
        for W in tl.subsets(range(m-2)):
            es=st.inside(g)
            for mask in range(1<<len(es)):
                flips={e for j,e in enumerate(es) if (mask>>j)&1}
                words+=check_planes(g,W,flips)
                count+=1
    print(f"PASS {count} W/GHZ choices and signs on all trees through 6 leaves, {words} configurations")
    print("PASS exact Markov marginals and two tangent programs vs full enumeration")


def family(g,W,flips,x):
    """Independent polynomial contraction. Colors agree at copies, differ at W nodes."""
    colored={}
    def assign(v,parent,c):
        if v<0:
            return
        remain=iter(t for t in range(3) if t!=c)
        for u in sorted(g[v]):
            if u==parent:
                colored[v,u]=c
                continue
            a=next(remain) if v in W else c
            colored[v,u]=a
            assign(u,v,a)
    root=min(W)
    assign(root,None,None)
    def val(word):
        def visit(v,parent):
            if v<0:
                return word[-v-1],1
            t={}
            z=1
            for u in g[v]:
                if u==parent:
                    continue
                b,c=visit(u,v)
                t[u]=b^int(st.edge(v,u) in flips)
                z*=c
            if v not in W:
                a,b=t.values()
                return a,z*int(a==b)
            bit=sum(t.values())%2
            if parent is None:
                if bit:
                    return 0,0
            else:
                t[parent]=bit
            a,b,_=tuple(j for _,j in sorted((colored[v,u],j) for u,j in t.items()))
            return bit,z*(x-1-2*a-b)
        return visit(root,None)[1]
    return [val(word) for word in product((0,1),repeat=len(g)-len([i for i in g if i>=0]))]


def family_tests():
    tested=0
    for m,edges in shapes(8):
        obj=dict(dims=[2]*m,cuts=sides(m,edges))
        g,_,_=tl.graph(obj)
        centers=tuple(i for i in g if i>=0 and min(g[i])>=0)
        if not centers:
            continue
        choices=[centers] if len(centers)==1 else [centers,centers[:1]]
        for absent in choices:
            W=tuple(i for i in g if i>=0 and i not in absent)
            for flips in st.options(g,W):
                cfg=configurations(g,W,flips)
                for x in range(5):
                    vals=family(g,W,flips,x)
                    result=invariant(dict(obj,values=vals),all_roots=False)
                    assert result["delta"]==(4*prod(x-i for i in range(1,5)))**len(W)
                    assert result["W_vertices"]==(len(W) if x else 0)
                    if not x:
                        continue
                    words={i for i,c in enumerate(vals) if c}
                    support={int("".join(map(str,w)),2) for w in cfg}
                    assert len(words)==len(support)
                    assert any({v^mask for v in words}==support for mask in range(2**m))
                tested+=1
    print(f"PASS {tested} signed polynomial families, generic value plus four roots each")


def optimization_tests():
    count=one=two=0
    for m,edges in shapes(8):
        for w in range(2):
            obj=dict(leaves=m,cuts=sides(m,edges))
            if w:
                obj["lengths"]=[1+(j*3)%5 for j in range(2*m-3)]
            t=st.compare(obj,True)
            a,b=map(F,t["sharp_constant_bits_enclosure"])
            assert 0<a<=b and b-a<=F(2,10**12)
            assert not t["unresolved_competitors"]
            for r in t["all_comparisons"]:
                count+=1
                if not r["remaining_normal"]:
                    continue
                lo,hi=map(F,r["interval"])
                assert lo<=hi<=F(r["prior_upper"])
                if len(r["remaining_normal"])==1:
                    assert r["exact_formula"] and r["signs_checked"]==3
                    assert hi-lo<=F(2,10**12)
                    one+=1
                else:
                    two+=1
                for val in r["constructed_intervals"]:
                    x,y=map(F,val["rate"])
                    assert 0<=x<=y and y-x<=F(2,10**12)
                    assert x<=F(r["prior_upper"])
            # All W with opposite bits reproduces the independent W simplex solver.
            g,_,_=tl.graph(obj)
            A=tuple(range(m-2))
            a,b,x=st.enclose(*st.model(g,A,st.inside(g)))
            c,d,_=tl.W_price(*tl.profile(g))
            length=tl.profile(g)[2]
            assert a<=tl.binary_log(F(2**length)/c)[1]
            assert b>=tl.binary_log(F(2**length)/d)[0]
    print(f"PASS {count} comparisons, including {one} single and {two} multiple remaining centres")
    print("PASS all-W matches the simplex solver, unit and unequal lengths through 8 leaves")
    obj=example("six_branch")
    for lengths in ([1]*9,[24,24,1,1,1,1,1,1,1]):
        t=st.compare(dict(obj,lengths=lengths),True)
        r,=[r for r in t["all_comparisons"] if r["remaining_normal"]]
        print("six leaves",lengths,"three marked, prior upper",r["prior_upper"],
              "exact formula",r["interval"],"global",t["sharp_constant_bits_enclosure"])
        if lengths[0]==1:
            assert r["interval"]==["0.362912532725","0.362912532726"]
            # General expression reduces to 3 h(q) + 4 h(q/2) + 2 h((1-q)/2).
            # Stationarity amounts to (1-q)^4 (2-q)^2 = q^5 (1+q).
            def derivative(q):
                return (1-q)**4*(2-q)**2-q**5*(1+q)
            left=F(554997749626,10**12)
            assert derivative(left)>0>derivative(left+F(1,10**12))
        else:
            assert r["interval"]==["1.446717769075","1.446717769076"]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    split_tests()
    support_tests()
    family_tests()
    optimization_tests()
