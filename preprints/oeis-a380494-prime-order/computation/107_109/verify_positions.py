"""Lower bounds on the index of 109 conditional on a 107/109 inversion."""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import gcd, prod
import sys

import numpy as np

from verify_progressions import (BLOCK, WIDTH, UNIT, WORKERS, DecimalCounts,
    baselines, candidates, ceil_div, compile_and_verify, cut_check, floor_cut,
    load_counter, prime_caps, replay_cuts, source_caps, tighten)

W = 64*25*49*11
CLASSES = [2**i*5**j*7**k*11**l for l in range(2) for k in range(3)
           for j in range(3) for i in range(7)]


def phi(n):
    ans = n
    for p in (2,5,7,11):
        if n%p == 0:
            ans -= ans//p
    return ans


def check_case(lib, bounds, supply, d, y):
    k = y//d-1
    need, _ = cut_check(d, k, bounds, supply, (d,))
    need = min(need, floor_cut(d, k, bounds, (d,)))
    eligible = {e:x for e,x in bounds.items() if e%3}
    caps = prime_caps(eligible, False)
    primes = sorted(caps)
    # Weight is 1000 [S(x)=d-1] - R [d does not divide x].
    # The auxiliary channel gets weight zero. Count its replacement below.
    c = DecimalCounts(lib, max(eligible.values()), d-1, 107, 0, False)
    a = gcd(d,W)
    b = d//a
    assert d in (54,63,66) and b in (3,9,27) and d%3==0
    assert all(gcd(p,d*W)==1 for p in primes)
    # Period W*b handles the class and the extra condition d does not divide x.
    period = W*b
    cells = np.array([phi(W//g)*(b-int(g%a==0)) for g in CLASSES],dtype=np.int64)
    assert sum(map(int,cells)) == period-period//d
    before = np.maximum(0, np.arange(len(c.base),dtype=np.int64)*(BLOCK*WIDTH)-1)
    ordinary = (before//W)[:,None]*np.array([phi(W//g) for g in CLASSES])[None,:]
    # Only full periods are charged. For a class with a not dividing g, no
    # member is divisible by d, so the shorter period W also applies.
    cost = (before//period)[:,None]*cells[None,:]
    mask = np.array([g%a!=0 for g in CLASSES])
    cost[:,mask] = ordinary[:,mask]
    pos = UNIT*c.base[:,0].astype(np.int64).cumsum(axis=0)

    # For m=p or pq, the oscillation of m*N_m-N over all classes combined
    # is at most (m-1)*sum_g 2^omega(W/g)*(1+[a|g]). This follows by writing
    # each class as a signed sum of ordinary multiples and removing d-multiples.
    terms = sum(2**sum((W//g)%p==0 for p in (2,5,7,11))*(1+int(g%a==0))
                for g in CLASSES)

    def charge(group):
        m = prod(group)
        limit = min(caps[p] for p in group)
        if len(group)==3:
            return UNIT*c.triple(m, limit)
        return c.error_range(m, limit)

    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        fees = [sum(pool.map(charge, combinations(primes,r))) for r in (1,2,3)]
    best = None
    for rate in range(16,51):
        peaks = np.maximum.accumulate(pos-rate*cost, axis=0)
        base = c.sum_peaks(eligible, primes, peaks)
        extra = sum(ceil_div(rate*terms*(prod(group)-1),prod(group))
                    for r in (1,2) for group in combinations(primes,r))
        # Apart from 1 and the k required d-multiples, the prefix contains
        # every member of V not divisible by d.
        other = ceil_div(UNIT*need-base-sum(fees)-extra, rate)
        answer = (1+k+other, rate, base, extra)
        if best is None or answer[0] > best[0]:
            best = answer
    size, rate, base, extra = best
    if d in (63,54):
        assert (rate,base+sum(fees)+extra)=={
            63:(35,599_771_932_362),54:(43,807_375_118_473)}[d]
    print('d', d, 'mandatory', k, 'need', need, 'rate', rate, 'base', base,
          'errors', fees, 'additional error', extra, 'size', size, flush=True)
    return size


def verify(library):
    raw, ys = candidates(baselines())
    b = replay_cuts(tighten({e:x//e*e for e,x in raw.items()}, ys, 18))
    supply = source_caps(b)
    sizes = {d:check_case(library,b,supply,d,ys[d]) for d in (63,54,66)}
    assert sizes == {63:79_208_543_520, 54:175_711_445_259, 66:251_817_587_014}
    print('109 must occur at index at least', min(sizes.values())+2, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to keep all verification checks enabled.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        verify(load_counter(sys.argv[2]))
    else:
        compile_and_verify(script=__file__)
