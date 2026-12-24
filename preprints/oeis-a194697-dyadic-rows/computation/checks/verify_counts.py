"""Finite cross-checks of OEIS prefixes, two simulators and theorems.

Run from any directory with Python 3.10 or later. No network access.
Only --save writes files. Each published data digest in prefixes.json
is for the ASCII comma-separated list, with no spaces or final newline.
The five lists are from https://oeis.org/<A-number>/internal (%S,%T,%U).
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import accumulate, pairwise
import json
from pathlib import Path

from evolution import corner_layers, copy, deviation, prefix, wedge_layers

HERE = Path(__file__).resolve().parent
DIRECTIONS = [(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]


def direct(m, n):
    """Full rescan from scratch. Rotate by octants, test midpoints.

    Edges are unordered pairs. For unit lattice sides and cell diagonals,
    repeated midpoints are exactly overlaps or interior intersections.
    """
    def midpoint(e):
        (x,y),(u,v) = e
        return x+u,y+v
    if m is None:
        lines = {frozenset(((0,0),(1,1)))}
        yield {((0,0),(1,1))}
        n -= 1
    else:
        staircase = [(-((i+1)//2),i//2) for i in range(2*m+1)]
        lines = {frozenset(p) for p in pairwise(staircase)}
    for _ in range(n):
        neighbors = defaultdict(set)
        taken = {midpoint(e) for e in lines}
        for e in lines:
            p,q = e
            neighbors[p].add(q)
            neighbors[q].add(p)
        proposals = set()
        for (x,y), adj in neighbors.items():
            if len(adj)!=1:
                continue
            if m is None:
                if (x,y)==(0,0) or 3*abs(x-y)>x+y:
                    continue
            elif (x,y)==(-m,m) or 2*y-x<0:
                continue
            (u,v), = adj
            direction = DIRECTIONS.index((x-u,y-v))
            for offset in (-1,1):
                a,b = DIRECTIONS[(direction+offset)%8]
                f = frozenset(((x,y),(x+a,y+b)))
                if midpoint(f) not in taken:
                    proposals.add(f)
        mult = Counter(map(midpoint,proposals))
        new = {e for e in proposals if mult[midpoint(e)]==1}
        lines.update(new)
        yield {tuple(sorted(e)) for e in new}


def compare(n=96):
    for m in (None,1,4,11,n+1):
        first = wedge_layers(n,audit=True) if m is None else corner_layers(m,n,audit=True)
        for t,(a,b) in enumerate(zip(first,direct(m,n),strict=True),1):
            assert a==b, (m,t,next(iter(a^b)))
    return 5*n


def prefixes():
    table = json.loads((HERE/"prefixes.json").read_bytes())
    narrow = [0]+list(map(len,wedge_layers(67)))
    corner = [0]+[len(list(corner_layers(n+1,n))[-1]) for n in range(1,20)]
    values = [list(accumulate(narrow)), narrow, list(accumulate(corner)),corner,[2*c for c in corner]]
    total = 0
    for k,data in zip(("A194442","A194443","A194694","A194695","A194697"),values,strict=True):
        entry = table[k]
        a,n = entry["offset"],entry["terms"]
        items = data[a:a+n]
        assert len(items)==n
        digest = sha256(",".join(map(str,items)).encode("ascii")).hexdigest()
        assert digest == entry["sha256"], (k,digest)
        total += n
    return total


def staircase(max_m=80):
    N = (4*max_m+10)//3+1
    reference = list(corner_layers(N+1,N))
    comparisons, hits = 0, []
    for m in range(1,max_m+1):
        bound = (4*m+10)//3
        for t,(a,b) in enumerate(zip(corner_layers(m,bound+1),reference),1):
            if t <= bound:
                assert a==b, (m,t,next(iter(a^b)))
                comparisons += 1
            elif a!=b and 3*t==4*m+11:
                hits.append([m,t,len(a),len(b)])
    assert hits[0]==[4,9,15,13]
    return {"layers":comparisons,"cases_at_plus_eleven":hits}


def row(k):
    n,h = 1<<k, 1<<(k-1)
    r = prefix(h)
    assert r==(n+4)//3
    goal = n+r+1
    all_layers = wedge_layers(goal)
    old_terms = sum(len(next(all_layers)) for _ in range(n))
    single = corner_layers(r+2,r+1)
    agreed = 0
    for t,(G,C) in enumerate(zip(all_layers,single,strict=True),1):
        A,B = copy(h,False,C), copy(h,True,C)
        if t<=r:
            assert not A&B and G==A|B, (k,t,len(A&B),len(G^(A|B)))
            agreed += len(G)
        else:
            d = len(G)-2*len(C)
            assert t==r+1 and G<=A|B and A&B and d==deviation(h)<0
            assert len(A&B)+len((A|B)-G)==-d
            return dict(k=k,N=n,width=r,edges_at_N=old_terms,edges_in_window=agreed,
                        next_narrow=len(G),next_corner=len(C),difference=d,
                        shared=len(A&B),absent=len((A|B)-G))
    raise RuntimeError("missing row")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--k",type=int,default=9)
    p.add_argument("--stairs",type=int,default=80)
    p.add_argument("--save",action="store_true")
    args = p.parse_args()
    if not __debug__ or args.k < 2 or args.stairs < 4:
        raise ValueError("enable assertions, use k>=2 and stairs>=4")
    report = dict(prefix_terms=prefixes(),simulator_layers=compare(),
                  max_stairs=args.stairs,staircase=staircase(args.stairs),dyadic=[])
    print("OEIS terms",report["prefix_terms"],"double simulation layers",report["simulator_layers"],
          "short-stair layers",report["staircase"]["layers"],flush=True)
    for k in range(2,args.k+1):
        item = row(k)
        print(item,flush=True)
        report["dyadic"].append(item)
    if args.save:
        (HERE/"counts.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
