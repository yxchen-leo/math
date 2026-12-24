"""Full enumeration and exact entropy comparison on each equality class.

The class counter counts sorted equality patterns before coalescing ones
with equal coefficient histograms. The bounded cache affects only speed.
"""
from collections import Counter
from functools import lru_cache
import argparse
import json
from pathlib import Path
import time
from arrangement import compositions, flats, integral_weights, spectrum, signature
from curvature import check, cost
from excess import check_excess

if not __debug__:
    raise RuntimeError("Run without -O to keep all invariant checks enabled.")


@lru_cache(maxsize=24000)
def verify_type(m,C,constant):
    tally=Counter()
    if constant:
        result=check(C,m,constant[0],constant[1],tally)
    else:
        result=check_excess(C,m,tally)
    return result,tuple(sorted(tally.items()))


def verify(m, *, limit=None, witness=None, verbose=False, frequency=200000,
           check_partitions=False, lower=None):
    start=time.monotonic()
    if lower is None:
        # The concavity of the ordinary binomial entropy itself is checked
        # in this independent base case, including the case of one bit.
        lower={1:(1,2),2:(6,5),3:(6,5),4:(6,5),5:(6,5),6:(6,5),7:(23,20)}.get(m,(1,2))
    total=0
    ranks=Counter()
    patterns=Counter()
    tally=Counter()
    hist={}
    partitions=set()
    for c in compositions(m):
        for rays, depth in flats(c, check=check_partitions):
            w=integral_weights(c,rays)
            spec=spectrum(w)
            C=tuple(sorted(cost(spec,m)))
            if check_partitions:
                key=signature(w)
                assert key not in partitions
                partitions.add(key)
            if witness:
                hist.setdefault(spec,w)
            result,counts=verify_type(m,C,lower if len(c)==1 else None)
            if result is not None:
                raise AssertionError(('uncertified',w,result))
            total+=1
            patterns[c]+=1
            ranks[m-len(c)+depth]+=1
            for D,amount in counts:
                tally[D]+=amount
            if total%frequency==0:
                print('progress',m,total,c,round(time.monotonic()-start,1),flush=True)
            if limit is not None and total>=limit:
                print('partial check only',total,verify_type.cache_info(),flush=True)
                return None
        if verbose:
            print('completed',c,patterns[c],total,round(time.monotonic()-start,1),flush=True)
    stats=dict(m=m,flats=total,by_rank=dict(sorted(ranks.items())),
               by_multiplicity={','.join(map(str,c)):v for c,v in patterns.items()},
               intervals_by_denominator=dict(sorted(tally.items())),
               scaled_equal_weights_bound=list(lower))
    if witness:
        from arrangement import dump
        dump(hist,ranks,witness/('fibers-'+str(m)+'.txt'))
        stats['histograms']=len(hist)
    print('complete',m,total,sorted(ranks.items()),sorted(tally.items()),
          'seconds',round(time.monotonic()-start,2),flush=True)
    return stats


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("m",type=int)
    cli.add_argument("--limit",type=int)
    cli.add_argument("--verbose",action="store_true")
    cli.add_argument("--witness",type=Path,help="save one list per histogram, memory intensive")
    cli.add_argument("--cross-check",action="store_true")
    cli.add_argument("--save",type=Path)
    args=cli.parse_args()
    assert 1<=args.m
    stats=verify(args.m,limit=args.limit,witness=args.witness,verbose=args.verbose,
                 check_partitions=args.cross_check)
    if args.save and stats is not None:
        args.save.write_text(json.dumps(stats,indent=2)+'\n',encoding='ascii',newline='\n')
