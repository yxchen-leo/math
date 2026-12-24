"""Finite rational tests for the signed Hadamard construction of Section 4.

No numerical optimization or assumption about an infinite-dimensional limit.
All column coordinates are in the logical blocks before applying J.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys


def columns(k, rng):
    n = 2 ** k
    perm = list(range(2 * n))
    rng.shuffle(perm)
    signs = [rng.choice((-1, 1)) for _ in perm]
    m = [tuple(s * (-1) ** (i & j).bit_count() for i in range(2 * n))
         for j, s in zip(perm, signs)]
    return m[:n // 2], m[n // 2:3 * n // 2]


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def test_layers(j, seed):
    rng = random.Random(seed)
    layers = [None] + [columns(k, rng) for k in range(1, j + 2)]
    for k in range(1, j + 2):
        u, v = layers[k]
        gram = u + v
        for i, x in enumerate(gram):
            for l, y in enumerate(gram):
                assert dot(x, y) == (i == l) * len(x)
    total, worst = 0, []
    for k in range(2, j + 1):
        u, v = layers[k]
        pre_v, post_u = layers[k - 1][1], layers[k + 1][0]
        n = len(v)
        assert len(u) == len(pre_v) == n // 2 and len(post_u) == n
        left = [[0] * (n + n // 2) for _ in range(n + n // 2)]
        maxima = []
        for r in range(2 * n):
            # Row for q_r restricted to the generator subspace.
            q = [x[r] for x in u + v]
            # Signed generator coefficients of n * w_r.
            co = [-2 * x[r] for x in u] + [x[r] for x in v]
            for i, a in enumerate(q):
                for b, val in enumerate(co):
                    left[i][b] += a * val
            adj_left = [dot(co[:n // 2], z) for z in zip(*pre_v)]
            middle = [dot(co, z) for z in zip(*(u + v))]
            adj_right = [dot(co[n // 2:], z) for z in zip(*post_u)]
            assert middle[r] == 0
            maxima.append(max(map(abs, adj_left + middle + adj_right)))
            total += 1
        # (2 n^2) times z_k - z_(k-1), with both forms evaluated on
        # the same ordered list of generators x_(k-1), x_k.
        for i, row in enumerate(left):
            assert row[i] == 2 * n * (-2 if i < n // 2 else 1)
            assert sum(map(abs, row)) == abs(row[i])
        assert sum(row[i] for i, row in enumerate(left)) == 0
        worst.append(str(F(max(maxima), n)))
    return dict(seed=seed, rows=total, max_abs_logical_coordinate=worst)


def moments(n):
    vals = [-1] * (n // 2) + [1] * (n // 2)
    s2 = list(combinations(vals, 2))
    s4 = list(combinations(vals, 4))
    assert F(sum(a * b for a, b in s2), len(s2)) == F(-1, n - 1)
    assert F(sum(a * b * c * d for a, b, c, d in s4), len(s4)) == F(3, (n-1)*(n-3))
    result = {}
    for l in (n // 4, n // 2):
        expected = F(l + 3 * l * (l - 1))
        expected -= F(4 * l * (l - 1) + 6 * l * (l - 1) * (l - 2), n - 1)
        expected += F(3 * l * (l - 1) * (l - 2) * (l - 3), (n - 1) * (n - 3))
        samples = list(combinations(vals, l))
        assert F(sum(sum(x)**4 for x in samples), len(samples)) == expected
        assert expected <= 6 * l * l
        independent = F(sum(sum(x)**4 for x in product((-1, 1), repeat=l)), 2 ** l)
        assert independent == l + 3 * l * (l - 1)
        result[l] = dict(without_replacement=str(expected / l**4),
                         independent=str(independent / l**4))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    summary = dict(fourth_moments={n: moments(n) for n in [4, 8, 12, 16]},
                   block_tests=[test_layers(6, s) for s in range(7)])
    if "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_text(
            json.dumps(summary, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("OK", sum(x["rows"] for x in summary["block_tests"]), "rows,",
          len(summary["fourth_moments"]), "balanced populations")
