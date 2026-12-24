"""Finite checks and integer upper bounds for separated covers of Z^k.
Run with Python 3.10+ and no packages. No internet access is used.
"""
from itertools import product
from math import comb, log, lgamma
from pathlib import Path
import argparse

def walsh(i, j):
    return 1 - 2 * ((i & j).bit_count() & 1)

def bent(i):
    return ((i & (i >> 1) & 5).bit_count() & 1)

def hits(v, offsets, w, s):
    return sum((x-b) % s < w for x, b in zip(v, offsets))

def small():
    offsets = [2 * bent(i) for i in range(16)]
    words = {(0,) * 16}
    for col in range(16):
        words = {tuple((x+a*walsh(j, col)) % 4 for j, x in enumerate(u))
                 for u in words for a in range(4)}
    assert len(words) == 64
    dist = {}
    for v in words:
        good = hits(v, offsets, 2, 4)
        dist[good] = dist.get(good, 0) + 1
    assert dist == {6: 32, 10: 32}
    # For every pair of consecutive legal residues (on either side of a
    # forbidden run), a change of interval requires a jump of at least 3.
    for g in range(44):
        for t in range(-46, 47):
            for u in range(t - 2, t + 3):
                if min((t-g) % 44, (u-g) % 44) >= 2:
                    assert (t-g)//44 == (u-g)//44
    return sorted(dist.items())

def multiplication(s):
    # Binary irreducibles z^2+z+1, z^3+z+1, z^4+z+1.
    pol = {4:7, 8:11, 16:19}[s]
    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a *= 2
            if a & s:
                a ^= pol
        return r
    F = range(s)
    assert all({mul(a, b) for a in F} == set(F) for b in range(1,s))
    return mul

def cross(s):
    mul = multiplication(s)
    F = range(s)
    def trace(x):
        return x & 1
    # Any nonzero F_2-linear form gives a nontrivial additive character.
    checks = 0
    counts = {}
    for a,b in product(F, repeat=2):
        if not a and not b:
            continue
        f = [mul(a,x) ^ mul(b,mul(x,x)) for x in F]
        for d in F:
            roots = [x for x in F if f[x] == d]
            assert len(roots) <= (2 if b else 1)
            for c in F:
                v = sum(1-2*trace(mul(c,x)) for x in roots)
                counts[v] = counts.get(v,0) + 1
                if s <= 8:
                    actual = sum(1-2*trace(mul(f[x]^d,y)^mul(c,x)) for x,y in product(F,repeat=2))
                    assert actual == s*v
                checks += 1
    return checks, sorted(counts.items())

def certified_q(N,s,w,log_card):
    """Smallest q certified by C(N,q) w^q 2^log_card < s^q."""
    if w >= s:
        return N+1
    # With s a power of 2, shift out the exact denominator.
    h = s.bit_length()-1
    assert s == 2**h
    def enough(q):
        if q > N:
            return True
        return (comb(N, q) * pow(w,q)).bit_length() + log_card <= h*q
    # Floating point only guides the search. Acceptance and minimality
    # use the two adjacent exact integer inequalities.
    low, high = 0, N+1
    while high > low+1:
        mid = (low+high)//2
        est = lgamma(N+1)-lgamma(mid+1)-lgamma(N-mid+1)
        if est+mid*log(w/s)+log_card*log(2) < 0:
            high = mid
        else:
            low = mid
    while not enough(high):
        high += 1
    while high > 1 and enough(high-1):
        high -= 1
    return high

def frame(k,r):
    best = (k+1,k,1,1)
    for h in range(2,16):
        s = 2**h
        d = s*s
        L = max(2,(k+d-1)//d)
        N = L*d
        if d >= k:
            break
        if L > d:
            continue
        B = 1 if L <= s else 2
        q = certified_q(N,s,B*r,h*d)
        best = min(best, (q,N,s,B))
    return best

def study():
    yield "Walsh order 16, all residue words modulo 4. Pairs (hits, frequency)"
    yield str(small())
    for s in [4,8,16]:
        yield f"Frame order {s}, all differences of bases. Cases and correlations divided by {s}"
        yield str(cross(s))
    yield "Integer bounds for separation 3. k, colors, extended rank, field order, entry bound"
    for k in (512,1024,4096,10000,16384,32768,65536,131072):
        yield "  ".join(map(str,(k,)+frame(k,2)))

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--save", action="store_true")
    a = ap.parse_args()
    text = "\n".join(study())+"\n"
    print(text,end="")
    if a.save:
        Path(__file__).with_name("frames.txt").write_text(text,encoding="utf8")
