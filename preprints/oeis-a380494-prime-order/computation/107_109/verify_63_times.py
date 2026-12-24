"""Bound the length of the suffix after the 63 progression crosses a level."""
from itertools import combinations
from math import gcd, prod, comb
import sys
import numpy as np
import verify_progressions as v
import verify_107_109 as old
from layers54 import Digits, lib54, STEP, G, W
from verify_54 import arithmetic
from verify_63_weight import LAST

PRICE = 18

def compulsory(bounds, h):
    lo0 = h//63
    k = LAST//63
    need1 = old.cut_check(63,k,bounds,{63:0},(63,),lo0)[0]
    need2 = 0
    for lo,hi,active in old.get_bands(bounds,63,k):
        if hi <= lo0: continue
        bad = old.minimal_divisors(e//gcd(e,63) for e in active if e!=63)
        poly = old.floor_polynomial(bad)
        need2 += max(0,sum(c*(hi//m-max(lo,lo0)//m) for m,c in poly))
    print('threshold', h, 'mandatory', need1, need2, flush=True)
    return min(need1,need2)

def interval_bound(lib,b):
    active = {e:y for e,y in b.items() if e%3}
    caps = v.prime_caps(active,False)
    counter = Digits(lib)
    counter.weights.fill(0)
    counter.code.fill(0)
    # Negative channel gives the same oscillation and records the cost
    # of the fourth-order positive term for the subtracted earlier set.
    counter.weights[1,62] = PRICE
    counter.code[62] = (1<<16)+PRICE
    counter.start(max(active.values()))
    profile = counter.base[:,1,:]
    peak = 0
    for j,g in enumerate(G):
        phi,terms = arithmetic(g)
        # Blocks i through j contain at least max(0,j-i-1) whole blocks.
        # Replace the volume by whole periods, at most one further period
        # lost. The upper bound separates the two endpoints.
        fee = (STEP//W)*phi
        delta = profile[:,j]-fee
        cumulative = np.r_[0,delta.cumsum()]
        gain = cumulative[1:]-np.minimum.accumulate(cumulative[:-1])
        peak += max(0,int(gain.max())+2*fee+phi)
    print('interval peak',peak,flush=True)
    mobius = sum(arithmetic(g)[1] for g in G)
    ordinary = mobius*sum(comb(len(caps),k) for k in (1,2,3))
    fourth = sum(min(caps[p] for p in a)//prod(a) for a in combinations(caps,4))
    fees = counter.charges(caps,(1,2,3))
    extra = counter.charges(caps,(4,))
    upper = peak+2*(fees+ordinary)+fourth+extra
    print('ordinary',ordinary,'fourth',fourth,'digit',fees,extra,'excess',upper,flush=True)
    return upper

def verify(lib):
    raw,ys = old.candidates(old.baselines())
    b = v.replay_cuts(old.tighten({e:t//e*e for e,t in raw.items()},ys,18))
    assert b[63]==LAST and ys[63]==LAST+63
    levels = [250*10**9,500*10**9,750*10**9,b[61]]
    need = [compulsory(b,h) for h in levels]
    excess = interval_bound(lib,b)
    for h,n in zip(levels,need):
        # t is just before the first output by 63 above h. Of n such
        # compulsory outputs in U after t, only one can have its source
        # at or before t. The final driver selecting y restores that one.
        bound = max(2*n,PRICE*n-excess)
        print('threshold',h,'suffix length at least',bound,flush=True)
        assert bound>=2*n

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Do not turn off assertions.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        verify(lib54(sys.argv[2]))
    else:
        v.compile_and_verify('layers54.c',__file__)
