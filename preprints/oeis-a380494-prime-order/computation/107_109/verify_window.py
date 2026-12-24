"""Finite exclusion windows for both remaining cases of the 107/109 order."""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import gcd, prod, lcm
import sys
import numpy as np

import verify_107_109 as old
import verify_progressions as v
from verify_66 import upper_sieve
import verify_positions as pos


def phi(n):
    q=n
    for p in (2,3,5,7,11):
        if n%p==0:
            q-=q//p
    return q


def size_ceiling(lib,b,scale,s):
    # Count U in three pieces: 3 does not divide x, 3 divides exactly once,
    # or x is a multiple of 9. In each piece put x=scale*z.
    assert (scale,s) in ((1,52),(3,60),(9,45))
    nine=scale==9
    w=pos.W*(9 if nine else 1)
    eligible={e:x for e,x in b.items() if nine or (e//gcd(e,scale))%3}
    caps={}
    for e,x in eligible.items():
        a=e//gcd(e,scale)
        p=a//gcd(a,w)
        if p>1:
            assert p>=13 and all(p%j for j in range(2,p))
            caps[p]=max(caps.get(p,0),x)
    from fractions import Fraction
    assert sum(Fraction(1,p) for p in caps)<1
    groups=[2**i*5**j*7**k*3**a*11**l for l in range(2) for a in range(3 if nine else 1)
            for k in range(3) for j in range(3) for i in range(7)]
    assert len(set(groups))==len(groups) and all(w%g==0 for g in groups)
    assert all(gcd(p,scale*w*3)==1 for p in caps)
    c=v.DecimalCounts(lib,max(eligible.values()),s,s,0,nine)
    before=c.base[:,0].cumsum(axis=0,dtype=np.int64)-c.base[:,0]
    length=scale*w*(1 if nine else 3)
    per=np.array([phi(w//g)*(1 if nine else 2) for g in groups],dtype=np.int64)
    assert sum(map(int,per)) == length//scale*(1 if nine else 2)//(1 if nine else 3)
    top=(np.arange(1,len(before)+1,dtype=np.int64)*v.WIDTH*v.BLOCK+length-1)//length
    volume=top[:,None]*per[None,:]
    # Every cell is a signed sum of ordinary divisibility indicators.
    terms=sum(2**sum((w//g)%p==0 for p in (2,3,5,7,11)) for g in groups)
    if not nine:
        terms*=2
    def discrepancy(group):
        m=prod(group)
        end=min(caps[p] for p in group)
        if len(group)==3:
            n=end//(m*scale)
            return n if nine else n-n//3
        return c.error_range(m,end)
    with ThreadPoolExecutor(max_workers=v.WORKERS) as pool:
        single,pair,third=[sum(pool.map(discrepancy,combinations(caps,k))) for k in (1,2,3)]
    err=sum(v.ceil_div(terms*(prod(g)-1),prod(g)) for k in (1,2) for g in combinations(caps,k))
    count=b[s+1]//(s+1)
    def bound(r):
        peak=int((1000*volume-r*before).max(axis=0).sum())
        # error_range uses 1000 per digit match. Convert only that piece
        # back to unscaled counts, with outward rounding.
        return (r*count+v.ceil_div(r*(single+pair),1000)+peak+1000*(err+third))//1000
    lo,hi=0,60000
    while lo<hi:
        mid=(lo+hi)//2
        if bound(mid)<=bound(mid+1):
            hi=mid
        else:
            lo=mid+1
    ans=bound(lo)
    print('size ceiling',scale,s,'rate',lo,'digit cap',count,'discrepancies',single,pair,
          'volume error',err,'triples',third,'upper outside initial 1',ans,flush=True)
    # With arbitrary last digit sum only one of the three caps can need
    # the extra allowance of one predecessor, since all others have a successor.
    return ans,v.ceil_div(lo,1000)


def bands(b,mod,group,limit,upper):
    # Counts at the ends of 2-billion-wide bands, in x-coordinates.
    steps=list(range(0,limit,2_000_000_000))+[limit]
    marks=sorted(set(steps).union(x for x in b.values() if x<limit))
    running=0
    curve={0:0}
    sieve=upper_sieve if upper else old.lower_brun
    for lo,hi in zip(marks,marks[1:]):
        bad=old.minimal_divisors(e//gcd(e,mod) for e,z in b.items() if e not in group and z>=hi)
        running+=sieve(bad,lo//mod,hi//mod)
        curve[hi]=running
    return steps,[curve[x] for x in steps]


def size_floor(lib,b,caps,d,y):
    # The old comparison pays for V minus mandatory d-multiples. Use further
    # disjoint non-V, non-mandatory labels forced by competing drivers.
    rate={63:35,54:43}[d]
    prev=pos.check_case(lib,b,caps,d,y)
    oldneed=min(old.cut_check(d,y//d-1,b,caps,(d,))[0],old.floor_cut(d,y//d-1,b,(d,)))
    direct={63:599_771_932_362,54:807_375_118_473}[d]
    assert prev==y//d+v.ceil_div(1000*oldneed-direct,rate)
    small=(96,99,102,108)
    helpers=(51,57,69,39,42) if d==63 else (51,57,69,39,78,33,66,42)
    group=(d,*helpers,*small)
    need=min(old.cut_check(d,y//d-1,b,caps,group)[0],old.floor_cut(d,y//d-1,b,group))
    free=sum(caps[e] for e in small)
    allowed=sum(e%3==0 for e in helpers)
    assert allowed==len(helpers)
    paid=[d]
    total=0
    for e in helpers:
        steps,upper=bands(b,lcm(e,d),group,y-d,True)
        _,outside=bands(b,e,{f for f in b if f%3==0 and f not in paid},y-d,False)
        extra=max(1000*upper[i+1]-rate*outside[i] for i,a in enumerate(steps[:-1]) if a<=b[e])
        paid.append(e)
        total+=extra
        print('position debit',d,e,extra,flush=True)
    floor=y//d+v.ceil_div(1000*(need-free)-direct-total,rate)
    print('size floor',d,'need',need,'small',free,'extra',total,'lower',floor,flush=True)
    return floor


def verify(lib):
    raw,ys=old.candidates(old.baselines())
    b=v.replay_cuts(old.tighten({e:x//e*e for e,x in raw.items()},ys,18))
    caps=old.source_caps(b)
    assert all(b[d]==ys[d]-d for d in (54,63))
    assert all(f not in (54,63) for f in (53,61,46))
    sizes,exceptions=zip(*(size_ceiling(lib,b,k,s) for k,s in ((1,52),(3,60),(9,45))))
    assert sizes==(335_239_165_435,135_428_152_078,122_293_351_718)
    assert exceptions==(19,8,6)
    ceiling=1+sum(sizes)
    print('upper bound for |U|',ceiling,flush=True)
    first=ceiling+max(exceptions)+2
    assert first==592_960_669_253
    print('unconditional upper bound for the first of 107 and 109',first,flush=True)
    for d in (63,54):
        floor=size_floor(lib,b,caps,d,ys[d])
        assert floor=={63:103_829_269_975,54:210_383_243_909}[d]
        print('109 index interval',d,floor+2,ceiling+2,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable checks.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        verify(v.load_counter(sys.argv[2]))
    else:
        v.compile_and_verify(script=__file__)
