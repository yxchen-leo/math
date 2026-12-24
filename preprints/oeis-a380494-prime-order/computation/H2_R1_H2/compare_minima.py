"""For twin pairs try the stronger comparison of Q(s) with Q(s+2).
Only integer and rational arithmetic is used. No finite order is asserted.
"""
import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
ETA = Fraction(1, 10**10)


def z(s, d):
    return Fraction(3*(2*d-s)**2, 22*s)


def drivers(s, width):
    lo = max(2, (s-width+1)//2)
    hi = (s+width)//2
    return sorted(range(lo+(1-lo) % 9, hi+1, 9), key=lambda d: abs(2*d-s))


def budget(s):
    """A lower bound 1+gain for F_* Q(s+2) / V(s+2).
    For t=s+2 the second smallest word with sum t is at least
    (1+0.9/C)*V(t) with C=t%9+1 in {1,4,7}, so 1/8 is safe.
    """
    t = s+2
    m, r = divmod(t, 9)
    assert r in (0, 3, 6)
    for e in drivers(t, isqrt(22*t//24)):
        if ((r+1)*pow(10, m, e)-1) % e == 0:
            return z(t, e), e
    return Fraction(1, 8), 0


def test(p):
    s = p-1
    m, r = divmod(s, 9)
    c = r+3
    assert c in (4, 7, 10)
    gain, e = budget(s)
    # Allowed savings are rounded down, even when both high places are used.
    def saving(j):
        return Fraction(1, c*10**(m-j)) if m-j <= 12 else 0
    for d in drivers(s, isqrt(6*s)):
        delta = z(s, d)
        bound = (1-ETA)*(1+gain)*(1-delta)
        if bound < 1-2*saving(m):
            break
        target = (c*pow(10, m, d)-1) % d
        # Use the largest exponent for each residue, since repetitions
        # are allowed and the lower bound on the saving is increasing.
        top = {}
        a = 1
        for j in range(m+1):
            top[a] = j
            a = 10*a % d
        for residue, j in top.items():
            k = top.get((target-residue) % d)
            if k is not None and 1-saving(j)-saving(k) <= bound:
                assert (target-pow(10,j,d)-pow(10,k,d)) % d == 0
                return d, max(j,k), min(j,k), e, gain
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--file", type=Path, default=HERE/"two_digits_misses.tsv")
    ap.add_argument("--hits", type=Path)
    opts = ap.parse_args()
    primes = [int(s) for s in opts.file.read_text(encoding="ascii").splitlines()[1:]]
    rows, left = [], []
    for p in primes:
        result = test(p)
        if result:
            rows.append((p, *result))
        else:
            left.append(p)
    print("examined", len(primes), "extra hits", len(rows), "left", len(left))
    print("unresolved", left)
    if opts.hits:
        data = ["p\td\tj\tk\te\tgain"]+["\t".join(map(str,r)) for r in rows]
        opts.hits.write_text("\n".join(data)+"\n", encoding="ascii")


if __name__ == "__main__":
    main()
