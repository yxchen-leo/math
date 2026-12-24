"""Cross-check full or matching partial transcripts of the two nine-bit audits.
Usage: python -B compare_nine.py [first.json second.json]
This is a consistency check. Each program must also verify its own inequalities.
"""
import json, sys
from pathlib import Path
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Assertions required")

def compare(first,second):
    with open(first,encoding="utf-8-sig") as f:a=json.load(f)
    with open(second,encoding="utf-8-sig") as f:b=json.load(f)
    for key in ("m","range","nodes","minimum_times_1e10","lower","full","records","profiles"):
        assert a[key]==b[key],key
    assert a["m"]==9 and Q(a["lower"])>Q(1,100)
    start,stop=a["range"]
    assert 0<=start<stop<=256
    assert len(a["nodes"])==len(a["minimum_times_1e10"])==25
    for t,x,y in zip(range(start,stop),a["blocks"],b["blocks"],strict=True):
        for key in ("m","tag","labels","total","records","sizes","rank","checksum","objective"):
            assert x[key]==y[key],(t,key)
        assert x["tag"]==t and x["m"]==9
        assert sum(x["rank"])==sum(x["sizes"])==x["total"]
        assert len(x["objective"])==25
        for v in (x,y):assert len(v["slack"])==25 and min(v["slack"])>=0
    assert a["full"]==sum(x["total"] for x in a["blocks"])
    assert a["records"]==sum(x["records"] for x in a["blocks"])
    assert a["minimum_times_1e10"]==list(map(min,zip(*(x["objective"] for x in a["blocks"]))))
    out={k:a[k] for k in ("range","full","records","profiles","lower")}
    out["min_slacks"]=[min(min(x["slack"]) for x in r["blocks"]) for r in (a,b)]
    out["visits"]=[sum(x["visits"] for x in r["blocks"]) for r in (a,b)]
    return out

if __name__=="__main__":
    d=Path(__file__).resolve().parent/"data"
    args=sys.argv[1:] or [d/"audit_nine.json",d/"second_nine.json"]
    print(json.dumps(compare(*args),indent=2))
