"""Refine the 63 position bound by separating multiples of 3 and 9."""
from math import gcd
import sys
import verify_progressions as v
import verify_107_109 as old
from layers54 import Digits, lib54, ceil_div
from verify_63_weight import LAST, forced_price

def layer_bound(lib, bounds, scale):
    assert scale in (1, 3)
    active = {}
    for e, y in bounds.items():
        f = e // gcd(e, scale)
        if f % 3:
            active[f] = max(active.get(f, 0), y)
    caps = v.prime_caps(active, False)
    counter = Digits(lib)
    counter.weights.fill(0)
    counter.code.fill(0)
    for s in range(1,145):
        cost = gcd(s+1, 63)
        if scale == 1:
            w = (10*cost if s % 3 else 20)-51
        else:
            w = (cost-2) if s % 3 == 0 else 0
        if w:
            channel = int(w < 0)
            counter.weights[channel,s] = abs(w)
            counter.code[s] = (channel << 16) + abs(w)
    counter.start(max(active.values()))
    pos, neg = counter.base[:,0], counter.base[:,1]
    peak = sum(map(int, ((pos-neg).cumsum(axis=0)+neg).max(axis=0)))
    fees = counter.charges(caps)
    print('layer', scale, 'peak', peak, 'fees', fees, 'total', peak+fees, flush=True)
    return peak+fees

def verify(lib):
    raw, ys = old.candidates(old.baselines())
    b = v.replay_cuts(old.tighten({e:t//e*e for e,t in raw.items()}, ys, 18))
    assert ys[63] == LAST+63
    floor = forced_price(b)
    hist = old.histogram(1, max(b.values()))
    assert max(b.values()) < 10**13
    exceptions = [s for s in range(9, 13*9+1, 9) if (s+1)%7 == 0]
    assert exceptions == [27,90]
    exceptional = int(hist[exceptions].sum())
    print('outside X', exceptional, flush=True)
    upper = layer_bound(lib,b,1) + 10*layer_bound(lib,b,3) + 19*exceptional
    size = 1 + ceil_div(10*floor - 10 - upper, 51)
    print('excess', upper, 'prefix', size, '109 index at least', size+2, flush=True)
    assert size+2 > 174560446193

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Do not turn off assertions.')
    if len(sys.argv) == 3 and sys.argv[1] == '--compiled':
        verify(lib54(sys.argv[2]))
    else:
        v.compile_and_verify('layers54.c',__file__)
