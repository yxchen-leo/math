"""A direct segmented sieve, independent of the inclusion-exclusion code."""
from math import gcd
from pathlib import Path
import json

def left(row,d,last):
    heights=row[124:]
    top=(last-1)//d
    start=heights[d]//d+1
    avoid=[(e//gcd(e,d),min(top,h//d)) for e,h in enumerate(heights)
           if e>=2 and h>=d*start]
    total=0
    width=4_000_000
    for lo in range(start,top+1,width):
        hi=min(top,lo+width-1)
        seen=bytearray(hi-lo+1)
        for m,t in avoid:
            first=lo+(-lo)%m
            bound=min(hi,t)
            if first<=bound:
                seen[first-lo:bound-lo+1:m]=b'\1'*((bound-first)//m+1)
        total+=seen.count(0)
    return total

if __name__=="__main__":
    rows=[json.loads(s) for s in Path(__file__).with_name("checkpoints.jsonl").read_text().splitlines()]
    for a,v in zip(rows[-2:],[(24878709,2239860049),(0,2217843206)]):
        pair=left(a,61,899999999899),left(a,63,999999999999)
        print(a[0],*pair,flush=True)
        if pair!=v:raise ArithmeticError("reserve count mismatch")
