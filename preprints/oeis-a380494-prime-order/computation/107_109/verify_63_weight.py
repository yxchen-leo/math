"""A weighted lower bound on the location of a putative 63 trigger."""
from fractions import Fraction
from itertools import combinations
from math import gcd,prod,comb
import sys
import numpy as np
import verify_progressions as v
import verify_107_109 as old
from layers54 import Digits,lib54,STEP,G,ceil_div

LAST=10**12-1-63
# A cost of s means that gcd(driver,63)=s.
COST=(1,3,7,9,21,63)
PERIOD=64*25*11*81*49
SLOPE=11  # prices are doubled in the signed comparison

def forced_price(b):
    """Uniform error in replacing each layer of the progressions by P4."""
    primes=sorted(v.prime_caps({e:x for e,x in b.items() if e%3},False))
    assert sum(Fraction(1,p) for p in primes)<1
    assert sorted({gcd(d,63) for d in b})==list(COST)
    assert all(d//gcd(d,PERIOD) in [1,*primes] for d in b)
    assert b[63]==LAST
    caps={p:min(LAST,max(x for e,x in b.items() if e%p==0)) for p in primes}
    # The oscillation of the class count error for an interval is bounded
    # by one per Mobius term (difference of fractional parts).
    terms=prod(2*e+1 for e in (6,2,1,4,2))
    assert terms==8775
    sizes=sum(comb(len(primes),k) for k in range(5))
    rounding=(63+62)*terms*sizes
    fifth=62*sum(min(caps[p] for p in a)//prod(a) for a in combinations(primes,5))
    lower=LAST-rounding-fifth
    print('floor error',rounding,'order five',fifth,'price floor',lower,flush=True)
    return lower

def weight(s):
    return 2*gcd(s+1,63)-SLOPE+(14-SLOPE)*int((s+1)%3==0)

def verify(lib):
    raw,ys=old.candidates(old.baselines())
    b=v.replay_cuts(old.tighten({e:t//e*e for e,t in raw.items()},ys,18))
    assert ys[63]==LAST+63
    lower=forced_price(b)
    active={e:z for e,z in b.items() if e%3}
    caps=v.prime_caps(active,False)
    c=Digits(lib)
    c.weights.fill(0)
    c.code.fill(0)
    for s in range(1,145):
        w=weight(s)
        if w:
            k=int(w<0)
            c.weights[k,s]=abs(w)
            c.code[s]=(k<<16)+abs(w)
    c.start(max(active.values()))
    # Uniform peak is valid without using any individual caps.
    pos=c.base[:,0]
    neg=c.base[:,1]
    peaks=((pos-neg).cumsum(axis=0)+neg).max(axis=0)
    peak=sum(map(int,peaks))
    print('peak',peak,flush=True)
    fees=c.charges(caps)
    total=peak+fees
    # Initial 1 has cost 1 and is not in V or paid by a multiple of 3.
    # All other labels outside V are selected by a driver divisible by 3.
    size=1+ceil_div(2*lower-2-total,SLOPE)
    print('twice-price excess',total,'prefix lower bound',size,'109 index at least',size+2,flush=True)
    assert size+2>103829269977

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not turn off assertions.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        verify(lib54(sys.argv[2]))
    else:
        v.compile_and_verify('layers54.c',__file__)
