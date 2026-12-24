"""Independent direct enumeration of d>H and p^a | n/d, p^a>H.

No identity C = Lambda - P is used. The fixed-point convention of the
companion C program is matched so both endpoints can be compared exactly.
Default maximum z is 14, so the largest checked interval crosses segment
boundaries. This is a finite test only.
"""
from pathlib import Path
from functools import lru_cache
from math import isqrt
from sys import argv
from ParityFinite import check_log, cutoff, rational_totals, S

@lru_cache(maxsize=32768)
def log_bottom(n):
    k = n.bit_length()-1
    a = 1 << k
    t = ((n-a)*S)//(n+a)
    tt = t*t//S
    ans = k*372130558
    for j in range(11):
        ans += 2*(t//(2*j+1))
        t = t*tt//S
    return ans

def interval(coeffs):
    lo = hi = 0
    for p, e in coeffs.items():
        if e:
            term = e*log_bottom(p)
            lo += term+100*min(e,0)
            hi += term+100*max(e,0)
    return lo,hi

def smallest(n):
    f = [0]*(n+1)
    for p in range(3,isqrt(n)+1,2):
        if not f[p]:
            for j in range(p*p,n+1,2*p):
                if not f[j]:
                    f[j] = p
    return f

def at(n, H, factor):
    # Enumerate squarefree divisors with their Mobius coefficients.
    z, divs, primes, sf = n, [(1,1)], [], True
    while z != 1:
        p = factor[z] or z
        z //= p
        primes.append(p)
        divs += [(d*p,-u) for d,u in divs]
        while z%p == 0:
            sf = False
            z //= p
    coeffs = {}
    K = 0
    for d,u in divs:
        if d*d<n:
            K += u
        if d>H:
            cofactor = n//d
            for p in primes:
                power = p
                while cofactor%power == 0:
                    if power > H:
                        coeffs[p] = coeffs.get(p,0)+u
                    power *= p
    prime = int(factor[n]==0)
    triple = bool(sf and len(primes)==3 and K==-2)
    return (interval(coeffs),interval({n:prime}),interval({n:prime-sf*K})),prime,triple

def verify(line):
    z,H,count,twins,triples,sums = rational_totals(line)
    X = z**5
    assert cutoff(z)==H
    first = (X//2+1)|1
    smallest_prime = smallest(X)
    prev,pr,tr = at(first-2,H,smallest_prime)
    totals = [[0,0] for _ in range(3)]
    seen=both=tt=0
    for q in range(first,X+1,2):
        current,p,t = at(q,H,smallest_prime)
        for item,a,b in zip(totals,prev,current):
            vals = [x*y for x in a for y in b]
            item[0] += min(vals)
            item[1] += max(vals)
        both += pr*p
        tt += tr*t
        seen += 1
        prev,pr,tr = current,p,t
    assert (seen,both,tt)==(count,twins,triples)
    for item,expected in zip(totals,sums):
        assert all(got==true*S*S for got,true in zip(item,expected)), (z,item,expected)
    print(z,H,seen,both,tt,'OK',flush=True)

if __name__ == '__main__':
    check_log()
    max_z = int(argv[1]) if len(argv)>1 else 14
    assert 2<=max_z<=30
    rows = Path(__file__).with_name('windows.raw').read_text(encoding='utf-8-sig').splitlines()
    chosen = [line for line in rows if int(line.split()[0])<=max_z]
    assert len(chosen)==max_z-1
    print('z H odd_q twins triple_pairs exact_endpoints')
    for line in chosen:
        verify(line)
