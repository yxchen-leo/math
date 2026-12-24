"""Cross-check generic maxima, four-copy price intervals, and examples."""
import json
from itertools import product
from fractions import Fraction as F
import four_price as fp
import rectangular_dp as r
import signed_tree as st
import tree_loss as tl
from check_reduction import shapes
from check_forest import sides


def check_maximum():
    total=sets=0
    for m,tree in shapes(6):
        g,_,_=tl.graph(dict(leaves=m,cuts=sides(m,tree),lengths=[1+(2*i)%5 for i in range(2*m-3)]))
        edges=fp.edges(g)
        X={e:((1,1),(1,2)) for e in st.inside(g)}
        Y={e:((3,5),(2,1)) for e in st.inside(g)}
        for k in range(1<<(m-2)):
            W=[i for i in range(m-2) if k>>i&1]
            max_val=0
            for state in product((0,1),repeat=len(edges)):
                chosen={e for i,e in enumerate(edges) if state[i]}
                deg=[sum(v in e for e in chosen) for v in range(m-2)]
                if any(a==1 or (a==3 and i in W) for i,a in enumerate(deg)):
                    continue
                sets+=1
                max_val=max(max_val,sum(g[i][j] for i,j in chosen))
            assert fp.local(g,W)[0]==max_val
            for pairs in [X,Y]:
                score,proof=r.direct(g,W,pairs)
                assert score==max_val
                total+=1
    print(f"PASS {sets} feasible local sets checked by exhaustive enumeration; {total} positive-matrix maxima")


def overlap(a,b):
    x,y=map(F,a)
    u,v=map(F,b)
    return max(x,u)<=min(y,v)


def small_tests():
    count=0
    for m,tree in shapes(6):
        obj=dict(leaves=m,cuts=sides(m,tree))
        g,_,_=tl.graph(obj)
        es=st.inside(g)
        for W in [list(range(m-2)),[0],list(range(0,m-2,2))]:
            for mask in [0,1,(1<<len(es))-1]:
                flips=tuple(e for i,e in enumerate(es) if mask>>i&1)
                data=dict(obj,W=W,pairings=[[i,j,r.X] for i,j in flips])
                res=fp.estimate(data,8,False,False)
                assert res["monomial"] and res["four_copy_price"]["tolerance_met"]
                a,b,_=st.enclose(*st.model(g,W,flips))
                L=F(2*m-3)
                assert overlap(res["actual_price_interval"],(L-b,L-a))
                count+=1
    print(f"PASS {count} four-copy prices vs independently optimized signed entropy, through 6 leaves")


def nine_tests():
    with open("examples/nine_mixed.json",encoding="utf-8") as f:
        obj=json.load(f)
    tests=[(None,["36.8131468389","36.8131468390"]),
           (((1,1),(1,2)),["38.6623425012","38.6623425013"]),
           (((1,1),(1,-1)),["38.6623425012","38.6623425013"]),
           (r.I,["38.3412246477","38.3412246478"])]
    for M,expected in tests:
        data=dict(obj) if M is None else dict(obj,pairings=[[i,j,M] for i,j,G in obj["pairings"]])
        ans=fp.estimate(data,9,True,True)
        assert ans["generic_maximum"]["interval"]==tests[1][1]
        assert ans["four_copy_price"]["interval"]==expected
        assert ans["actual_price_interval"][0]==expected[0]
        assert ans["actual_price_interval"][1]==expected[1] and ans["directional_cross_check"]
        print("nine leaves",M,"H4",expected,"actual bounds",ans["actual_price_interval"])
    print("PASS 4 mixed, positive, signed-entry and identity cases with rechecked rational mixtures")


def check_partial():
    obj=dict(leaves=4,cuts=[[0],[1],[2],[3],[0,1]],W=[0,1],pairings=[[0,1,r.X]])
    ans=fp.estimate(obj,9,True,True,budget=1)
    assert not ans["four_copy_price"]["tolerance_met"]
    assert overlap(ans["actual_price_interval"],["4.245112497836","4.245112497837"])
    report=ans["four_copy_price"]
    report["mixture"][0]["selected"]=fp.edges(tl.graph(obj)[0])
    try:
        fp.verify(tl.graph(obj)[0],obj["W"],{(0,1):r.X},report,9,False)
    except ValueError:
        pass
    else:
        raise AssertionError("tampered mixture accepted")
    print("PASS early-stop enclosure and rejection of a false four-copy mixture")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    check_maximum()
    small_tests()
    nine_tests()
    check_partial()
