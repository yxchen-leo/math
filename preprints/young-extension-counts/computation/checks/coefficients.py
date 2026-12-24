"""Exact finite audits for MO 444983. No third-party packages.
Use the ordinary alternant and the factorial alternant directly.
No bosonization formulas are used to generate the values being tested.
"""
import argparse
import csv
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path


def raise_one(lam, k):
    """Terms in p_k s_lam by moving one exponent in an alternant."""
    n = len(lam)
    for i in range(n + k):
        x = (lam[i] if i < n else 0) - i + k
        j = min(i, n)
        while j > 0 and lam[j - 1] - (j - 1) < x:
            j -= 1
        if j and lam[j - 1] - (j - 1) == x:
            continue
        if i >= n and x <= -n and i > n:
            continue
        a = lam[:j] + (x + j,) + tuple(h + 1 for h in lam[j:i])
        if i > n:
            a += (1,) * (i - n)
        yield a + lam[i + 1:], (-1) ** (i - j)


def multiply(w, k):
    v = defaultdict(int)
    for lam, c in w.items():
        for mu, sign in raise_one(lam, k):
            v[mu] += c * sign
    return {mu: c for mu, c in v.items() if c}


def scaled_alternant(lam, deficit):
    """Sum source factorial alternant coefficients over all source shapes.
    Scale by 2 for deficit 1 or 24 for deficit 2, at the formal value N=0.
    A source exponent is m = lambda_i-i + drop, using one-based i.
    """
    if deficit == 0:
        return 1
    x = [v - i for i, v in enumerate(lam, 1)]
    x.extend((-len(lam) - 1, -len(lam) - 2))
    terms = []
    result = 0
    for i, a in enumerate(x):
        m = a + 1
        if i == 0 or x[i - 1] > m:
            if deficit == 1:
                result -= m * m
            else:
                result += 6 * m * m * sum(terms)
            terms.append(m * m)
        elif deficit == 2 and (i == 1 or x[i - 2] > m + 1):
            # Two successive equal rows may both be raised.
            result += 6 * m * m * (m + 1) ** 2
        if deficit == 2:
            m = a + 2
            e = 3 * m**4 - 4 * m**3 + m
            if i == 0 or x[i - 1] > m:
                result += e
            elif x[i - 1] < m and (i == 1 or x[i - 2] > m):
                result -= e
    return result


@lru_cache(None)
def coefficient(rho, deficit):
    """Coefficient of p_rho in B_(sum(rho)+deficit), for distinct parts."""
    assert deficit in (0, 1, 2) and len(set(rho)) == len(rho)
    w = {(): 1}
    z = 1
    for k in sorted(rho):
        w = multiply(w, k)
        z *= k
    num = sum(c * scaled_alternant(lam, deficit) for lam, c in w.items())
    return F(num, z * (1, 2, 24)[deficit])


def check(last):
    for r in range(2, last, 2):
        assert coefficient((r,), 0) == 0
        for s in range(r + 2, last + 1, 2):
            k = r + s + 2
            delta = int(s == r + 2)
            x = coefficient((r, s), 1)
            y = coefficient((k - 1,), 1)
            t = coefficient((1, r, s), 1) - x
            m = coefficient((r, s), 2)
            formula = F(r*r, 2) + s*s + 3*s + r + 2
            formula += delta * F((r+1) * (r*r + 3*r + 1), 24)
            assert coefficient((r, s), 0) == 0
            assert (x, y, t, m) == (-2, -k//2, -delta, formula), (r, s, x, y, t, m, formula)
            yield (r, s, k, x, y, t, m, m-k*(k-1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--last", type=int, default=32)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    rows = list(check(args.last))
    if args.save:
        with Path(__file__).with_suffix(".csv").open("w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(("r", "s", "k", "D1_pair", "D1_single", "D1_triple", "D2_pair", "residual"))
            w.writerows(rows)
    print("Exact alternant audit passed for", len(rows), "pairs with s <=", args.last)


if __name__ == "__main__":
    main()
