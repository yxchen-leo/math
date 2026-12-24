"""Residual polynomials on faces of the binary Newton polygon.
No external packages. The Toeplitz trace proof uses integers as bit arrays.
"""
from argparse import ArgumentParser
import json
from math import factorial
from pathlib import Path
from roundtrip import down, parts
from core_faces import core, valuation


def runners(lam, q):
    n = len(lam)
    cols = [[] for _ in range(q)]
    for i, x in enumerate(lam):
        b = x+n-i-1
        cols[b % q].append(b//q)
    return [tuple(x+i+1-len(c) for i, x in enumerate(c)
                  if x+i+1 > len(c)) for c in cols]


def polynomial(lam):
    # For a 2-core the denominator of each coefficient is odd.
    out = 0
    for i, d in enumerate(down(lam)):
        s = valuation(d, 2)-valuation(factorial(i), 2)
        assert s >= 0
        if not s:
            out |= 1 << i
    return out


def product(x, y):
    r = 0
    while y:
        if y & 1:
            r ^= x
        x <<= 1
        y >>= 1
    return r


def check_faces(lam):
    row = [valuation(x, 2)-valuation(factorial(i), 2)
           for i, x in enumerate(down(lam))]
    q = 1
    tested = 0
    while True:
        scores = [q*x+(q-1)*j for j, x in enumerate(row)]
        low = min(scores)
        minimizers = [j for j, v in enumerate(scores) if v == low]
        shift = minimizers[0]
        assert all((j-shift) % q == 0 for j in minimizers)
        f = sum(1 << ((j-shift)//q) for j in minimizers)
        v = 1
        for runner in runners(lam, q):
            v = product(v, polynomial(core(runner, 2)))
        assert v == f and shift == sum(lam)-sum(core(lam, 2*q)), (lam, q)
        tested += 1
        if q >= len(row):
            return tested
        q *= 2


def logrow(m, h):
    """The first h coefficients of t P'_m/P_m in order, packed high to low.
    In a matrix the bit i*m+j holds entry (i,j). Whole-row shifts are
    multiplication on the left by the truncated shift or its transpose.
    """
    if m <= 0 or h <= 0:
        raise ValueError("positive dimensions required")
    mask = (1 << (m*m))-1
    diagonal = sum(1 << (i*(m+1)) for i in range(m))
    powers = [1 << j for j in range(m.bit_length())]
    g = 0
    for a in powers:
        g ^= diagonal >> (m*(a-1))
    prev = [g]
    code = (g & diagonal).bit_count() & 1
    for k in range(1, h):
        v = 0
        for a in powers:
            v ^= prev[-1] >> (m*(a-1))
        for a in powers:
            if 2*a > k:
                break
            v ^= prev[k-2*a] << (m*a)
        v &= mask
        prev.append(v)
        code = code*2+((v & diagonal).bit_count() & 1)
    return code


def logpoly(u, h):
    """Direct division with low to high degrees, used as an independent test."""
    assert u & 1
    v = 0
    for k in range(1, h+1):
        d = (k & (u >> k) & 1) ^ (((u >> 1) & v).bit_count() & 1)
        v = v*2+d
    return v


def independence(n, h):
    pivot = {}
    marks = []
    for m in range(1, n+1):
        v = logrow(m, h)
        if m <= 7:
            p = polynomial(tuple(range(m, 0, -1)))
            assert v == logpoly(p, h)
        while v:
            b = v.bit_length()
            if b not in pivot:
                pivot[b] = v
                marks.append(h+1-b)
                break
            v ^= pivot[b]
        else:
            raise ValueError("no pivot at height "+str(m))
    return marks


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    ap = ArgumentParser()
    ap.add_argument("--through", type=int, default=24)
    ap.add_argument("--height", type=int, default=256)
    ap.add_argument("--save", action="store_true")
    args = ap.parse_args()
    checks = sum(check_faces(lam) for n in range(args.through+1) for lam in parts(n))
    h = 4*args.height
    marks = independence(args.height, h)
    print(checks, "faces.", len(marks), "independent rows. Last pivot position", max(marks))
    if args.save:
        info = dict(through=args.through, faces=checks, columns=h,
                    independent=len(marks), pivot_degrees=marks)
        Path(__file__).with_suffix(".json").write_text(
            json.dumps(info, indent=2)+"\n", encoding="utf8")


if __name__ == "__main__":
    main()
