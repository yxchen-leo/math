"""Check the predicted p-adic Newton polygon from deletion recursion.
The comparisons are exact integer inequalities. Python standard library only.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from math import factorial, isqrt
from pathlib import Path
from roundtrip import down, parts, transpose


def primes(n):
    return [p for p in range(2, n+1)
            if all(p % j for j in range(2, isqrt(p)+1))]


def valuation(x, p):
    if x < 1:
        raise ValueError("positive arguments only")
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j


def core(lam, q):
    """Pack the occupied sites in each residue class of the beta set."""
    n = len(lam)
    m = Counter((x+n-1-i) % q for i, x in enumerate(lam))
    b = sorted((a+q*i for a, c in m.items() for i in range(c)), reverse=True)
    return tuple(x+i-n+1 for i, x in enumerate(b) if x+i-n+1 > 0)


def hooks(lam):
    t = transpose(lam)
    return tuple(x+t[j]-i-j-1 for i, x in enumerate(lam) for j in range(x))


def check(lam, p, hook):
    n = sum(lam)
    d = down(lam)
    y = [valuation(a, p)-valuation(factorial(k), p) for k, a in enumerate(d)]
    # Negative slopes -s_r. Count the horizontal length of each segment.
    K = []
    q = 1
    while True:
        q *= p
        k = n-sum(core(lam, q))
        assert k == q * sum(h % q == 0 for h in hook)
        K.append(k)
        if not k:
            break
    y0 = 0
    vertices = {0: 0}
    for r in range(len(K)-1, 0, -1):
        q = p**r
        left, right = K[r], K[r-1]
        slope = (q-1)//(p-1)
        # The denominator is q and the numerator is -slope.
        assert (right-left) % q == 0
        for j in range(left, right+1):
            assert q*(y[j]-y0) >= -slope*(j-left), (lam, p, j)
        y0 -= slope*((right-left)//q)
        vertices[right] = y0
    assert all(y[j] >= y0 for j in range(K[0], n+1))
    assert all(y[k] == v for k, v in vertices.items())
    assert y[n] == y0
    # Conversely, minimize the ordinate plus the midpoint slope times k.
    for r, right in enumerate(K, 1):
        q = p**r
        b = 2*((q-1)//(p-1))-1
        score = [2*q*v+b*j for j, v in enumerate(y)]
        assert score.count(min(score)) == 1 and score.index(min(score)) == right
    # Modulo p the normalized shifted Schur sum is that of the core.
    kappa = core(lam, p)
    e = down(kappa)
    def norm(v):
        m = len(v)-1
        return [v[m-h]*factorial(m)//(v[m]*factorial(m-h)) % p for h in range(m+1)]
    assert norm(d) == norm(e)+[0]*(n-sum(kappa))
    return len(K), len(vertices)-1


def main(top):
    out = dict(through=top, partitions=0, prime_comparisons=0,
               core_comparisons=0, sloping_segments=0)
    for n in range(top+1):
        pv = primes(n)
        for lam in parts(n):
            out["partitions"] += 1
            h = hooks(lam)
            for p in pv:
                levels, slopes = check(lam, p, h)
                out["prime_comparisons"] += 1
                out["core_comparisons"] += levels
                out["sloping_segments"] += slopes
    return out


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    ap = ArgumentParser()
    ap.add_argument("--through", type=int, default=24)
    ap.add_argument("--save", action="store_true")
    args = ap.parse_args()
    data = json.dumps(main(args.through), indent=2)+"\n"
    print(data, end="")
    if args.save:
        Path(__file__).with_suffix(".json").write_text(data, encoding="utf8")
