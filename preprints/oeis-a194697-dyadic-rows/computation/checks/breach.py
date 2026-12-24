"""First discrepancy of a truncated staircase, in the band 3n - 4m <= 14.

Compare the theorem directly to the differences of unordered edge sets.
Also check both boundary coefficients against the absorbing Pascal walk.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from evolution import corner_layers, edge


def power(x):
    return x>0 and not x&(x-1)


def lower(a):
    return (a>=1 and power(a+1)) or (a>=2 and power(a+2))


def middle(a):
    return a==0 or (a>=3 and power(a+1)) or (a>=5 and power(a+3))


def prediction(m):
    a,r=divmod(m,3)
    if r==0 and lower(a):
        return 12
    if r==1:
        if lower(a):
            return 11
        if middle(a):
            return 14
    return None


def additional(m,c):
    x,y=-m-1,m+int(c!=12)
    offsets=[(-1,-1),(-1,1)] if c==11 else [(-1,0),(0,-1)]
    return {edge((x,y),(x+i,y+j)) for i,j in offsets}


def compare(max_m):
    N=(4*max_m+14)//3
    ref=list(corner_layers(N+1,N))
    counters={11:[],12:[],14:[]}
    total=0
    for m in range(1,max_m+1):
        pred=prediction(m)
        first=None
        for n,F in enumerate(corner_layers(m,(4*m+14)//3),1):
            total+=1
            if F!=ref[n-1]:
                c=3*n-4*m
                assert c==pred and F>=ref[n-1], (m,n,c,pred)
                assert F-ref[n-1]==additional(m,c)
                counters[c].append(m)
                first=c
                break
        assert first==pred,(m,first,pred)
    return {"max_stairs":max_m,"layers":total,"first_error_by_excess":counters}


def coefficients(N):
    # Least significant bit encodes height one. Shifting right deletes
    # incoming paths to the absorbing height zero.
    support=4
    for a in range(N+1):
        assert bool(support&1)==lower(a),a
        assert bool(support&4)==middle(a),a
        for _ in range(2):
            support=(support<<1)^(support>>1)
    return 2*(N+1)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stairs",type=int,default=256)
    parser.add_argument("--a",type=int,default=65536)
    parser.add_argument("--save",action="store_true")
    args=parser.parse_args()
    if args.stairs<1 or args.a<0 or not __debug__:
        raise ValueError("need positive stair count, nonnegative a and assertions")
    result=compare(args.stairs)
    result["pascal_checks"]=coefficients(args.a)
    print(result)
    if args.save:
        Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
