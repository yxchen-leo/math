"""Check logical words and the two cluster choices from Section 5.

All equalities use integers. The checks are finite and independent of any
claim about a limit, the infinite-dimensional ambient space, or a theorem
on its operators. Python 3.10 or later.
"""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import itertools
import json
import random


def sign(r):
    return 1 - 2 * (r & 1)


def signed_items(layer, i, second):
    if second:
        return {(layer + 1, 4 * i + j): sign(j >> 1) for j in range(4)}
    return {(layer, 2 * i + j): sign(j) for j in range(2)}


def vector(layer, i):
    return signed_items(layer, i, False) | signed_items(layer, i, True)


def evaluations(t, r):
    # Restrict one physical coordinate on the Walsh column basis to the
    # logical generators. Compute both possible incidences explicitly.
    for k in (t, t - 1):
        if k < 1:
            continue
        i = r // (2 if k == t else 4)
        yield (k, i), vector(k, i)[t, r]


def forms(k, i):
    for later, denom in ((False, 2), (True, 4)):
        total = Counter()
        for (t, r), a in signed_items(k, i, later).items():
            for key, value in evaluations(t, r):
                total[key] += a * value
        assert total == Counter({(k, i): denom})


def color(t, r):
    return 4 * (t % 2) + (r % 4)


def varying(t, r):
    c = color(t, r)
    return sum(1 << (t + 1 - j) for j in range(1, t - 1) if j % 8 == c)


def cluster(t, r, low):
    c = color(t, r)
    fixed = sum(1 << (t + 1 - j) for j in range(1, t)
                if (j % 8 == c) == low)
    return t, r & (fixed | 3)


def residual(k, r):
    terms = Counter()
    for (t, i), a in (((k, r >> 1), sign(r)), ((k - 1, r >> 2), -sign(r >> 1))):
        for pos, value in vector(t, i).items():
            terms[pos] += a * value
    assert terms[k, r] == 0
    del terms[k, r]
    assert len(terms) == 9 and sum(map(abs, terms.values())) == 10
    assert Counter(t for t, _ in terms) == Counter({k - 1: 2, k: 3, k + 1: 4})
    return sorted(terms.items())


def group(k, rows):
    m = len(rows)
    for low in (False, True):
        assert len({cluster(k, r, low) for r in rows}) == (m if low else 1)
    for same in zip(*(residual(k, r) for r in rows)):
        assert len(set(a for _, a in same)) == 1
        positions = [pos for pos, _ in same]
        assert len(set(positions)) == m
        assert all(color(*pos) != color(k, rows[0]) for pos in positions)
        for low in (False, True):
            assert len({cluster(t, s, low) for t, s in positions}) == (1 if low else m)


def exhaustive(k):
    parts = defaultdict(list)
    matrix = Counter()
    for r in range(2 ** (k + 1)):
        parts[r & ~varying(k, r)].append(r)
        # Formula (5) after restriction to the span of the generators.
        # Scale both sides by 2^(k+1). The expected matrix is diagonal.
        for key, val in evaluations(k, r):
            matrix[key, (k, r // 2)] += val * sign(r)
            matrix[key, (k - 1, r // 4)] -= val * sign(r >> 1)
    diag = {}
    for t, scale in [(k, 2), (k - 1, -4)]:
        for i in range(2 ** t):
            diag[(t, i), (t, i)] = scale
            forms(t, i)
            for low in (False, True):
                assert len({cluster(*p, low) for p in vector(t, i)}) == 6
    assert matrix == Counter(diag)
    for rows in parts.values():
        assert len(rows) >= 2 ** ((k - 2) // 8)
        assert len(rows) == 2 ** varying(k, rows[0]).bit_count()
        group(k, rows)
    return dict(k=k, rows=2 ** (k + 1), groups=len(parts), size_histogram=dict(
        sorted(Counter(map(len, parts.values())).items())))


def small_dyadic():
    # Equal-sign cancellation and the normalized second moment in one cluster.
    for n in [1, 2, 4, 8]:
        eps = list(itertools.product((-1, 1), repeat=n))
        for i in range(n):
            for j in range(n):
                assert sum(a[i] * a[j] for a in eps) == (i == j) * len(eps)
        for a in eps:
            total = 0
            for b in range(n):
                value = sum(x * sign((j & b).bit_count()) for j, x in enumerate(a))
                total += value * value
            assert total == n * n


def spaced():
    # Fixed seed, members of very large groups, no exponential enumeration.
    rng = random.Random(463904)
    checks = 0
    for k in [12, 19, 47, 98, 167, 511, 1024]:
        for suffix in range(4):
            r = 4 * rng.getrandbits(k - 1) + suffix
            mask = varying(k, r)
            assert mask.bit_count() >= (k - 2) // 8
            members = sorted({r, r ^ mask} |
                             {r ^ (rng.getrandbits(k + 1) & mask) for _ in range(31)})
            group(k, members)
            checks += len(members)
    return checks


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--last", type=int, default=13)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    assert 2 <= args.last <= 17 and __debug__
    small_dyadic()
    result = dict(exhaustive=[exhaustive(k) for k in range(2, args.last + 1)],
                  sample_rows=spaced(), seed=463904, walsh_orders=[1, 2, 4, 8])
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.save:
        Path(__file__).with_suffix(".json").write_text(data, encoding="utf-8")
    print("OK", sum(rec["rows"] for rec in result["exhaustive"]),
          "rows,", result["sample_rows"], "additional rows")
