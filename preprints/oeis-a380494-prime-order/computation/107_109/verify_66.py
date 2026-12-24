"""Integer certificate for the 66 branch of a hypothetical 109/107 inversion.

Run with Python, NumPy and a C compiler. Uses the previous coverage verifier
and the same progression_counts.c block-counting routines.
"""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod
import sys

import numpy as np

import verify_107_109 as old
import verify_progressions as v

Y = 2 * (10**12 - 1)
LIMIT = Y - 66
SCALE = 1000
R = 710
PRICES = {33:400, 36:60}
EXTRA = (42,48,51,57,69,78)
SMALL = (96,99,102)
G = (66,*PRICES,*EXTRA,*SMALL)
WIDTH = v.WIDTH*v.BLOCK
MERGE = 10
STEP = WIDTH*MERGE
N = (Y+2)//STEP
W = 64*25*49*11
CLASSES = [2**i*5**j*7**k*11**l for l in range(2) for k in range(3)
           for j in range(3) for i in range(7)]
assert WIDTH == 400_000_000 and STEP*N == Y+2
assert all(gcd(e,3)==1 for e in [66-1,*(e-1 for e in PRICES)])


@lru_cache(None)
def upper_poly(bad):
    # Sieve the small factors exactly, use inclusion-exclusion through
    # the pair term on the rest. This bounds the survivors from above.
    small = tuple(m for m in bad if old.BRUN_WHEEL%m == 0)
    rest = tuple(m for m in bad if old.BRUN_WHEEL%m)
    terms = []
    for size in (0,1,2):
        for subset in combinations(rest, size):
            m = lcm(1,*subset)
            reduced = old.minimal_divisors(f//gcd(f,m) for f in small)
            if 1 not in reduced:
                terms.append((m,(-1)**size,old.table(reduced)))
    return terms


def upper_sieve(bad,lo,hi):
    total = 0
    for m,c,(tab,n) in upper_poly(bad):
        a,b = lo//m,hi//m
        t = len(tab)
        total += c*((b//t-a//t)*n+tab[b%t]-tab[a%t])
    assert total >= 0
    return min(total,hi-lo)


def curve(bounds, divisor, side, upper):
    """Bounds at each grid point for labels having no producer outside side."""
    result = [0]
    k = LIMIT//divisor
    tops = {e:min(k,x//divisor) for e,x in bounds.items() if e not in side}
    thresholds = sorted({0,k,*tops.values()})
    band = 0
    lo = total = 0
    sieve = upper_sieve if upper else old.lower_brun
    for i in range(1,N+1):
        stop = min(k,(i*STEP-1)//divisor)
        while lo < stop:
            hi = min(stop,thresholds[band+1])
            bad = old.minimal_divisors(e//gcd(divisor,e) for e,t in tops.items() if t>=hi)
            total += sieve(bad,lo,hi)
            lo = hi
            if hi==thresholds[band+1]:
                band += 1
        result.append(total)
    return result


class Signed:
    def __init__(self,lib,b):
        self.b = b
        self.eligible = {e:x for e,x in b.items() if e%3}
        self.caps = v.prime_caps(self.eligible,False)
        self.primes = sorted(self.caps)
        maxval = max(self.eligible.values())
        self.main = v.DecimalCounts(lib,maxval,65,60,R,False)
        self.aux = v.DecimalCounts(lib,maxval,32,35,0,False)
        self.keep = np.array([g%22!=0 for g in CLASSES])
        self.hist60 = {}
        self.want = {1,*self.primes}
        self.want.update(p*q for p in (13,17,19,23) for q in self.primes if p!=q)
        self.store60(1,self.main.base)
        self.pos,self.neg = self.signed(self.main.base,self.aux.base)
        mandatory = int(self.main.base[:N*MERGE,1,:][:,~self.keep].sum())
        assert mandatory == old.histogram(66,LIMIT)[60]
        self.mandatory = mandatory
        print('compulsory C60 on multiples of 66',mandatory,flush=True)

    def store60(self,m,counts):
        # Save coarse bins only for the moduli needed by the disjoint charges.
        if m not in self.want:
            return
        assert len(counts)>=N*MERGE
        self.hist60[m] = counts[:N*MERGE,1].reshape(N,MERGE,len(CLASSES)).sum(axis=1,dtype=np.int64)

    def signed(self,main,aux):
        pos = SCALE*main[:,0].astype(np.int64)
        pos += PRICES[33]*aux[:,0].astype(np.int64)
        pos += PRICES[36]*aux[:,1].astype(np.int64)
        neg = R*main[:,1].astype(np.int64)
        # All these 60-labels are paid for separately, regardless of membership in V.
        neg[:N*MERGE,~self.keep] = 0
        return pos,neg

    def fee(self,subset):
        m = prod(subset)
        limit = min(self.caps[p] for p in subset)
        if len(subset)==3:
            ans = SCALE*self.main.triple(m,limit)
            ans += sum(amt*ctr.triple(m,limit) for amt,ctr in self.triples)
            return ans
        if m in self.want:
            limit = max(limit,Y)
        main = self.main.split_hist(m,limit)
        self.store60(m,main)
        aux = self.aux.split_hist(m,limit)
        pos,neg = self.signed(main,aux)
        n = len(pos)
        assert np.all(pos<=self.pos[:n]) and np.all(neg<=self.neg[:n])
        up = (m-1)*pos + (self.neg[:n]-neg)
        down = (m-1)*neg + (self.pos[:n]-pos)
        end = (up-down).cumsum(axis=0)
        high = (end+down).max(axis=0)
        low = (end-up).min(axis=0)
        return v.ceil_div(int((high-low).sum()),m)

    def upper(self):
        from copy import copy
        other = copy(self.aux)
        other.s = 35
        self.triples = [(PRICES[33],self.aux),(PRICES[36],other)]
        peaks = np.maximum.accumulate((self.pos-self.neg).cumsum(axis=0)+self.neg,axis=0)
        base = self.main.sum_peaks(self.eligible,self.primes,peaks)
        budget = R*(self.b[61]//61-self.mandatory)
        print('budget',budget,'peak bound',base,flush=True)
        charges = []
        with ThreadPoolExecutor(max_workers=v.WORKERS) as pool:
            for r in (1,2,3):
                value = sum(pool.map(self.fee,combinations(self.primes,r)))
                print('error',r,value,flush=True)
                charges.append(value)
        return budget+base+sum(charges)

    def external(self,e,prior):
        # S(x)=60 implies 3 || x. Once gcd(x,W)=g is fixed, the
        # remaining factor of each eligible divisor is 1 or a single prime.
        # Exclude all possible non-3 producers, 66, and earlier charged sets.
        avoid = {f:z for f,z in self.b.items() if f%3 or f in prior}
        assert 66 in avoid and e%3==0 and e%9!=0
        result = np.zeros(N,dtype=np.int64)
        for col,g in enumerate(CLASSES):
            p = e//gcd(e,3*g)
            if gcd(p,W)!=1:
                continue
            assert p in (1,13,17,19,23)
            hits = self.hist60[p][:,col].copy()
            caps = {}
            for f,top in avoid.items():
                q = f//gcd(f,3*g*p)
                if gcd(q,W)!=1:
                    continue
                assert q==1 or q in self.primes
                assert gcd(p,q)==1
                caps[q] = max(caps.get(q,0),top)
            for q,top in caps.items():
                stop = top//STEP+1
                hits[:stop] -= self.hist60[p*q][:stop,col]
            result += np.maximum(hits,0)
        return [0,*map(int,result.cumsum())]


def finish(signed,upper):
    b = signed.b
    caps = old.source_caps(b)
    need = min(old.cut_check(66,LIMIT//66,b,caps,G)[0],
               old.floor_cut(66,LIMIT//66,b,G))
    free = sum(caps[e] for e in SMALL)
    print('demand',need,'low-supply drivers',free,flush=True)
    credit = 0
    prior = [66]
    for e in (*EXTRA,*PRICES):
        weight = PRICES.get(e,0)
        private = curve(b,e,(e,),False) if weight else [0]*(N+1)
        rescue = curve(b,lcm(e,66),G,True)
        charged = signed.external(e,prior) if e in EXTRA else [0]*(N+1)
        if e in EXTRA:
            prior.append(e)
        # For H in [i*STEP,(i+1)*STEP), take the upper endpoint for positive
        # counts and the lower endpoint for amounts being subtracted.
        amount = max((SCALE-weight)*rescue[i+1]-weight*private[i]-R*charged[i]
                     for i in range(min(N,b[e]//STEP+1)))
        assert amount==0, (e,amount)
        print('driver',e,'maximum excess',amount,flush=True)
        credit += amount
    supply = (upper+credit)//SCALE+free
    print('required',need,'available',supply,'gap',need-supply,flush=True)
    assert (need,free,upper,supply)==(10_662_188_019,1_433_117,10_165_702_894_673,10_167_136_011)
    assert need>supply
    return need,supply


def verify(lib):
    raw,ys = old.candidates(old.baselines())
    b = v.replay_cuts(old.tighten({e:x//e*e for e,x in raw.items()},ys,18))
    assert ys[66]==Y and b[66]==LIMIT and b[61]==899_999_999_838
    signed = Signed(lib,b)
    assert signed.mandatory==3_090_543_471
    finish(signed,signed.upper())


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to keep all checks enabled.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        verify(v.load_counter(sys.argv[2]))
    else:
        v.compile_and_verify(script=__file__)
