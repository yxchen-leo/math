"""Exercise four-copy projections, arbitrary matrices, and sign enumeration."""
from itertools import product, permutations
from math import prod
from fractions import Fraction as F
import random
import json
import rectangular_dp as r
import signed_tree as s
import tree_loss as tl
from check_reduction import shapes
from check_forest import sides


def local():
    # Character (2,2) on S4: 2 for the identity or a double transposition,
    # -1 on 3-cycles, zero otherwise. 6 P = 1/2 times the character sum.
    for a,word in enumerate(r.bits):
        row=[0]*16
        for sigma in permutations(range(4)):
            fixed=sum(i==j for i,j in enumerate(sigma))
            char=(-1 if fixed==1 else 2 if fixed!=2 and all(sigma[sigma[i]]==i for i in range(4)) else 0)
            b=sum(word[j]<<(3-i) for i,j in enumerate(sigma))
            row[b]+=char
        P=r.project(r.unit4[a])
        assert all(2*x==y for x,y in zip(P,row))
        assert r.project(P)==tuple(6*x for x in P)
    n=0
    for w in (False,True):
        for i,j in product(range(16),repeat=2):
            z=[0]*16
            for k,word in enumerate(r.bits):
                z[k]=int(all(((a+b+c==1) if w else (a==b==c))
                             for a,b,c in zip(r.bits[i],r.bits[j],word)))
            assert tuple(z)==r.merge4(w,r.unit4[i],r.unit4[j])
            n+=1
    z=r.merge4(True,r.pair_a,r.pair_a)
    assert z==tuple(4*x for x in r.unit4[0])
    t=r.merge4(False,r.pair_a,r.pair_a)
    assert any(r.project(t))
    print(f"PASS 16 projector columns from all permutations, {n} vertex contractions")


def all_scores():
    # Deliberately independent: enumerate 0, 1, and half at the half-edges.
    # For each choice record ALL compatible bit flips at the half/half edges.
    n=systems=0
    for m,edges in shapes(6):
        obj=dict(leaves=m,cuts=sides(m,edges),lengths=[1+(5*i)%9 for i in range(2*m-3)])
        g=tl.graph(obj)[0]
        es=s.inside(g)
        for B in range(1<<(m-2)):
            W=[i for i in range(m-2) if B>>i&1]
            choices=[((2,0,0),(0,2,0),(0,0,2),(0,1,1),(1,0,1),(1,1,0)) if i in W
                     else ((0,0,0),(1,1,1),(2,2,2)) for i in range(m-2)]
            best={}
            for word in product(*choices):
                z={(i,j):q for i,v in enumerate(word) for j,q in zip(sorted(g[i]),v)}
                if any((z[i,j]==1)!=(z[j,i]==1) for i,j in es):
                    continue
                val=sum(g[i][j] for i,j in z if j<i and z[i,j]==1)
                free=tuple(e for e in es if z[e]==1)
                fixed={e for e in es if z[e]!=z[e[::-1]]}
                for bits in product((0,1),repeat=len(free)):
                    flips=frozenset(fixed|{e for bit,e in zip(bits,free) if bit})
                    best[flips]=max(val,best.get(flips,0))
                n+=1
            assert len(best)==2**len(es)
            for f,c in best.items():
                assert r.signed_score(g,W,f)==c
                a,sel=r.direct(g,W,{e:r.X for e in f})
                assert a==c and sum(g[i][j] for i,j in sel)==a
                systems+=1
    print(f"PASS {n} feasible half-integral vertex choices, {systems} signed systems")
    print("PASS direct joint projector score equals the ternary optimum in every signed case")


def random_matrix_tests():
    rng=random.Random(867731)
    ms=[(x,y) for x,y in product(product((-1,0,1),repeat=2),repeat=2) if r.det(x,y)]
    count=strict=0
    for m,E in shapes(9):
        if m<4:
            continue
        g=tl.graph(dict(leaves=m,cuts=sides(m,E)))[0]
        for j in range(9):
            for a in g:
                for b in g[a]:
                    if a<b:
                        g[a][b]=g[b][a]=rng.randint(0,17)
            W=[i for i in range(m-2) if rng.randrange(3)]
            pairs={e:rng.choice(ms) for e in s.inside(g)}
            lo,flips=r.compare(g,W,pairs)
            val,sel=r.direct(g,W,pairs)
            assert lo<=val
            assert r.signed_score(g,W,flips)==lo
            strict+=int(lo<val)
            count+=1
    assert strict>0
    print(f"PASS {count} exact integer-matrix comparisons through 9 leaves, {strict} strict for selected signs")


def crosscheck_formulas():
    count=0
    for m,E in shapes(7):
        obj=dict(leaves=m,cuts=sides(m,E),lengths=[1+(5*i)%7 for i in range(2*m-3)])
        x=s.compare(obj,True)
        y=s.compare(obj,True,True)
        assert x["exact_subsets"]==y["exact_subsets"]==x["subsets"]
        for a,b in zip(x["all_comparisons"],y["all_comparisons"]):
            assert a["marked"]==b["marked"]
            assert b["signs_checked"]==1<<(len(a["marked"])-1)
            u,v=map(F,a["interval"])
            p,q=map(F,b["interval"])
            assert max(u,p)<=min(v,q) and q-p<=F(2,10**12)
            count+=1
    print(f"PASS {count} short vs full sign formulas on asymmetric trees through 7 leaves")


def nine_leaves():
    with open("examples/nine_mixed.json",encoding="utf-8") as f:
        obj=json.load(f)
    x=r.analyze(obj)
    assert (x["actual_score"],x["signed_score"])==(32,27)
    t=s.compare(obj,True)
    z,=[h for h in t["all_comparisons"] if tuple(obj["W"])==h["marked"]]
    assert z["remaining_normal"]==[1,6] and z["signs_checked"]==16
    assert z["interval"]==["1.613992154314","1.613992154315"]
    assert t["sharp_constant_bits_enclosure"]==["3.361566412795","3.361566412796"]
    assert t["subsets"]==t["exact_subsets"]==127
    assert t["lower_witness"]["marked"]==(1,5,6)
    print("PASS disconnected GHZ example, exact four-copy score 32 and constructed score 27")
    print("  16 normalized signs, five prescribed W sites",z["interval"],"old upper",z["prior_upper"])
    print("  all 127 nonempty subsets",t["sharp_constant_bits_enclosure"],"witness",t["lower_witness"]["marked"])
    for broken in (dict(obj,pairings=[[1,5,[[1,1],[1,1]]]]),dict(obj,W=[0,0]),
                   dict(obj,W=[99]),dict(obj,pairings=[[1,6,[[0,1],[1,0]]]])):
        try:
            r.analyze(broken)
        except ValueError:
            continue
        raise AssertionError("bad data accepted")
    print("PASS 4 rejected inputs")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    local()
    all_scores()
    random_matrix_tests()
    crosscheck_formulas()
    nine_leaves()
