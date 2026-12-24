"""Exact checks for the dyadic estimate and six restricted seed boxes."""
from collections import defaultdict, deque
from fractions import Fraction
from math import gcd, lcm
from seed_bound import threshold, growth, graph, tail, factors, next_rows


def cyclic_core(s, H, Z):
    """Independent traversal from all seeds, recording both incidence maps."""
    seen=set()
    todo=deque()
    def add(row):
        if row not in seen:
            seen.add(row)
            todo.append(row)
            if len(seen)>100000:
                raise RuntimeError("limit reached")
    for a in range(1,H):
        for b in range(1,H+1-a):
            if gcd(a,b)==1:
                for z in range(-Z,Z+1):
                    if z and len(S:=factors(z))<=s:
                        add((a,b,z,S))
    pred=defaultdict(set)
    succ=defaultdict(set)
    while todo:
        row=todo.pop()
        a,b,z,S=row
        # Scan all possible e directly, independently of the square-root divisor code.
        children=set()
        for e in range(1,gcd(a+b,abs(z))+1):
            if (a+b)%e or z%e:
                continue
            zz=e*b-z//e
            if not zz:
                continue
            new=S|factors(zz)
            if len(new)>s:
                continue
            child=(b,(a+b)//e,zz,new)
            add(child)
            children.add(child)
            succ[row].add(child)
            pred[child].add(row)
        assert children==set(next_rows(row,s))
    size=len(seen),sum(map(len,succ.values()))
    todo=deque(u for u in seen if not pred[u] or not succ[u])
    while todo:
        u=todo.popleft()
        if u not in seen:
            continue
        seen.remove(u)
        for v in pred[u]:
            succ[v].remove(u)
            if not succ[v]:
                todo.append(v)
        for v in succ[u]:
            pred[v].remove(u)
            if not pred[v]:
                todo.append(v)
    # This is a fact about these particular six experiments only.
    assert all(len(succ[u])==len(pred[u])==1 for u in seen)
    circles=[]
    while seen:
        u=min(seen,key=lambda row:(row[:3],sorted(row[3])))
        c=[u]
        while (v:=next(iter(succ[c[-1]])))!=u:
            assert v not in c
            c.append(v)
        seen-=set(c)
        E=[]
        for (a,b,z,S),(bb,q,w,SS) in zip(c,c[1:]+c[:1]):
            e=(a+b)//q
            assert bb==b and SS==S and e*q==a+b and e*e*b==z+e*w
            E.append(e)
        drift=sum(Fraction(z,a*b) for a,b,z,S in c)
        L=lcm(*E)
        assert drift.denominator==1 and 0<drift<L
        circles.append((len(c),int(drift),L))
    return size,sorted(circles)


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    values={1:(165,500006),2:(318,3139594),3:(483,10010904),
            4:(656,23436134),5:(835,45904546),10:(1785,387597071)}
    for s in list(range(1,51))+[100,200]:
        t,W=threshold(s)
        assert t>=40*s and tail(s,t) and not tail(s,t-1)
        assert W==(s+1)*((3*t+64*(s-1)+5)**2+1)+4
        if s in values:
            assert values[s]==(t,W)
        for n in (40*s,t,t+1,10*t):
            lo,hi=[growth(s,i)[2]+1 for i in [n,n+1]]
            assert (hi*n*n<lo*(n+1)**2 and 3*hi**(5*s)<4*lo**(5*s))
    print("PASS 52 exact dyadic thresholds and 208 tail-ratio comparisons")
    tests=[
        (2,12,100,8280,10749,3347,[]),
        (3,8,40,1680,5710,4741,[]),
        (4,6,30,660,5297,5239,[]),
        (5,8,64,2688,32446,32868,[]),
        (6,6,30,660,21622,22675,[(12,6,8),(14,20,420)]),
        (8,4,10,100,24776,25446,[(8,6,112)]*2+[(12,6,8)]*2+
                                       [(16,8,168)]+[(19,20,5460)]*2)]
    for s,H,Z,seeds,states,edges,expected in tests:
        x=graph(s,H,Z)
        assert (x["seeds"],x["states"],x["edges"])==(seeds,states,edges)
        size,circles=cyclic_core(s,H,Z)
        assert size==(states,edges)
        assert x["acyclic"]==(not circles) and circles==expected
        print(x)
        print("  cycles (length, drift, lcm):", circles)
    try:
        graph(3,5,5,2)
    except OverflowError:
        pass
    else:
        raise AssertionError("search limit was ignored")
    print("PASS 6 restricted boxes: 4 acyclic, 9 non-liftable cycles in 2 cyclic boxes")
    print("These boxes are much smaller than the guaranteed bounds. No global exclusion.")


if __name__=="__main__":
    main()
