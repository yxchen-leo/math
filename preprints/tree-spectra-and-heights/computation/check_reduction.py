"""Independent checks for leaf removal, entropy enclosures and sharp loss families."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
import sys
from binary_tree import invariant
from check_binary import example
from check_forest import sides
from tree_loss import graph, loss, profile, reduce_tree, W_price, tangent, binary_log

if not __debug__:
    raise RuntimeError("Run without -O")


def shape_key(edges):
    g=defaultdict(list)
    for a,b in edges:
        g[a].append(b)
        g[b].append(a)
    def key(i,parent):
        if i>=0:
            return "x"
        return "("+''.join(sorted(key(j,i) for j in g[i] if j!=parent))+")"
    return min(key(v,None) for v in g if v<0)


def shapes(nmax):
    pool=[((0,-1),(1,-1),(2,-1))]
    for n in range(3,nmax+1):
        if n>3:
            out={}
            for tree in pool:
                for j,(a,b) in enumerate(tree):
                    v=2-n
                    candidate=tree[:j]+tree[j+1:]+((a,v),(b,v),(n-1,v))
                    out.setdefault(shape_key(candidate),candidate)
            pool=[out[k] for k in sorted(out)]
        for edges in pool:
            yield n,edges


def copy_test():
    # Three vectors on a common Hamming weight, with two equal pairings
    # and one crossed pairing. Enumerate all words, not only survivors.
    tests=0
    for n in range(1,17):
        for k in range(0,n//2+1,2):
            a=[(2*j,2*j+1) for j in range(k)]
            b=[(4*i+j,4*i+j+2) for i in range(k//2) for j in range(2)]
            for t in range(k,n-k+1):
                val=0
                for subset in combinations(range(n),t):
                    s=set(subset)
                    u=prod(int(j in s)-int(i in s) for i,j in a)
                    if u:
                        val+=u*u*prod(int(j in s)-int(i in s) for i,j in b)
                assert val==(-2)**(k//2)*comb(n-2*k,t-k)
                tests+=1
    print(f"PASS {tests} copy-map tests through n=16, every allowed even second-row length and weight")


def all_unit(max_n):
    counts=Counter()
    examined=0
    open_cases=[]
    for m,edges in shapes(max_n):
        counts[m]+=1
        data=dict(leaves=m,cuts=sides(m,edges))
        ans=loss(data)
        examined+=ans["subset_count"]
        assert ans["subset_count"]==2**(m-2)-1
        a,b=map(F,ans["sharp_constant_bits_enclosure"])
        assert 0<a<=b
        if ans["unresolved_competitors"]:
            open_cases.append((m,shape_key(edges)))
        else:
            assert b-a<=F(2,10**12)
        print(f"m={m} {shape_key(edges)} constant",*ans["sharp_constant_bits_enclosure"],
              "marked",ans["lower_witness"]["marked"],"unresolved",ans["unresolved_competitors"])
    assert tuple(counts.values())[:10]==(1,1,1,2,2,4,6,11,18,37)[:max_n-2]
    if max_n==12:
        assert examined==50971 and not open_cases
    print(f"PASS {sum(counts.values())} distinct unrooted shapes, {examined} internal subsets; {len(open_cases)} with unmatched upper candidates")




def realize(g,keep,x):
    """Directly contract a colored family on the original tree, with one flip per path."""
    root=min(keep)
    branches={}
    colored={}
    exchange=set()
    def targets(i,parent):
        if i in keep:
            return [i]
        return [j for k in g[i] if k!=parent for j in targets(k,i)]
    for i in keep:
        for j in g[i]:
            t=targets(j,i)
            assert len(t)<=1
            branches[i,j]=t[0] if t else None
    def assign(i,parent,c):
        choices=iter(k for k in range(3) if k!=c)
        for j in g[i]:
            dest=branches[i,j]
            if dest is not None and dest==parent:
                colored[i,j]=c
                continue
            col=next(choices)
            colored[i,j]=col
            if dest is not None:
                exchange.add(frozenset([i,j]))
                assign(dest,i,col)
    assign(root,None,None)
    leaves=sorted((v for v in g if v<0),reverse=True)
    def evaluate(bits):
        def rec(v,previous):
            if v<0:
                return bits[-v-1],1
            incoming={}
            scale=1
            for j in g[v]:
                if j==previous:
                    continue
                bit,val=rec(j,v)
                incoming[j]=bit^int(frozenset([j,v]) in exchange)
                scale*=val
            if v not in keep:
                a,b=incoming.values()
                return a,scale*int(a==b)
            bit=sum(incoming.values())%2
            if previous is not None:
                incoming[previous]=bit
            elif bit:
                return 0,0
            a,b,_=[t for k,t in sorted((colored[v,j],t) for j,t in incoming.items())]
            return bit,scale*(x-1-2*a-b)
        return rec(root,None)[1]
    return [evaluate(w) for w in product(range(2),repeat=len(leaves))]


def families():
    checked=0
    for n,edges in shapes(7):
        obj=dict(dims=[2]*n,cuts=sides(n,edges))
        g,groups,cuts=graph(obj)
        for k in range(1,n-1):
            for S in combinations(range(n-2),k):
                reduced=reduce_tree(g,S)
                terminal,es,L=profile(reduced)
                if terminal!=k+2:
                    continue
                # In each compressed edge, a pendant branch of length w uses
                # (w+1)/2 leaves; an interior corridor uses (w-1)/2 leaves.
                expected=Counter()
                for side,w in es:
                    assert w%2==1
                    r=(w-1)//2+int(len(side) in (1,terminal-1))
                    if r:
                        expected[sum(1<<j for j in side)]=r
                assert sum(expected.values())==n
                for x in range(5):
                    tensor=realize(g,set(S),x)
                    z=invariant(dict(obj,values=tensor),all_roots=False)
                    assert z["delta"]==(4*prod(x-j for j in range(1,5)))**k
                    if x==0:
                        continue
                    assert z["W_vertices"]==k
                    words=[j for j,c in enumerate(tensor) if c]
                    assert len(words)==terminal
                    def match(order):
                        masks=Counter()
                        for p in range(n):
                            t=sum(((j>>p)&1)<<i for i,j in enumerate(order))
                            if t&1:
                                t^=(1<<terminal)-1
                            masks[t]+=1
                        return masks==expected
                    assert any(match(w) for w in permutations(words))
                checked+=1
    print(f"PASS {checked} median-closed constructions up to 7 leaves, generic value and four specializations each")


def numeric_checks():
    # Cross-check the rational tangent bounds with the separate single-variable solver.
    from binary_tree import spectrum_interval,two_w_interval
    for u in ((1,1,1),(1,1,3),(2,3,1),(2,2,2)):
        data=dict(leaves=3,lengths=u)
        g,_,_=graph(data)
        m,es,L=profile(g)
        x,y=map(F,spectrum_interval(list(u),0)["normalized_interval"])
        a,b,p=W_price(m,es,L)
        assert x**L<=b and y**L>=a and y-x<=F(2,10**12)
        assert (a,b)==tangent(p,es)
    for u in ((1,1,1,1,1),(1,2,3,2,1),(1,2,2,3,4),(3,1,1,1,1)):
        data=dict(example("aligned"),lengths=u)
        g,_,_=graph(data)
        m,es,L=profile(g)
        x,y=map(F,two_w_interval(list(u[:2]),list(u[2:4]),u[4],False)["normalized_interval"])
        a,b,p=W_price(m,es,L)
        assert x**L<=b and y**L>=a and y-x<=F(2,10**12)
    for a in range(1,80):
        for b in (1,3,5,11,64):
            if a<b:
                continue
            lo,hi=binary_log(F(a,b))
            # Verify the signs after multiplying the log inequality by 1024.
            assert 2**int(1024*lo)*b**1024<=a**1024<=2**(int(1024*hi)+1)*b**1024
            assert hi-lo<F(1,10**19)
    # A strongly unbalanced tree can make the pin test weak. The program
    # must retain the simultaneous unpinned estimate as well.
    d=example("six_branch")
    r=loss(dict(d,lengths=[24,24,1,1,1,1,1,1,1]),detail=True)
    assert any(not s["attainable_family"] for s in r["all_comparisons"])
    t=loss(d,True)
    unmatched=[s for s in t["all_comparisons"] if not s["attainable_family"]]
    assert len(unmatched)==1 and unmatched[0]["pinned_vertex"] is not None
    assert not t["unresolved_competitors"]
    print("PASS tangent bounds vs direct equations, log brackets and forced uniform central vertex")


if __name__=="__main__":
    copy_test()
    numeric_checks()
    families()
    all_unit(int(sys.argv[1]) if len(sys.argv)>1 else 12)
