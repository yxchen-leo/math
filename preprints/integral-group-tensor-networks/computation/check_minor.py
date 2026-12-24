"""Exact arithmetic checks for the two pairings, descent, and an integer example."""
from itertools import combinations, product
from functools import cache
from math import prod
import json

if not __debug__:
    raise RuntimeError("Use Python without -O")


@cache
def sparse(pair, bit):
    """Row tensor. The four entries already include their signs."""
    i, j = pair
    records = []
    for x, y in product(range(2), repeat=2):
        row = (pair[x], pair[1-x], pair[y], pair[1-y])
        if bit:
            row = row[0], row[2], row[1], row[3]
        records.append((row, (-1)**(x+y)))
    return tuple(records)


def column(pair, bit):
    i, j = pair
    return (i, i, j, j) if bit else (i, j, i, j)


def read4(A, r, c, u, v):
    w = column(c, v)
    return sum(sign*prod(A[q][b] for q, b in zip(y, w))
               for y, sign in sparse(r, u))


def minor(A, r, c):
    i, j = r
    a, b = c
    return A[i][a]*A[j][b]-A[i][b]*A[j][a]


def paired_test():
    cnt = 0
    for a, b, c, d in product(range(-3, 4), repeat=4):
        A = ((a, b), (c, d))
        p = (0, 1)
        for x, y in product(range(2), repeat=2):
            assert read4(A, p, p, x, y) == (x == y)*(a*d-b*c)**2
            cnt += 1
    return cnt


def row4_extraction():
    # Every nonzero 2-minor of this integer matrix is a nonunit.
    A = ((2, 0, 0), (0, 3, 0), (0, 0, 5))
    pairs = list(combinations(range(3), 2))
    tags = list(product(range(2), repeat=3))
    weights = [minor(A, p, p)**6 for p in pairs]

    def bezout(a, b):
        if b == 0:
            return a, 1, 0
        g, x, y = bezout(b, a % b)
        return g, y, x-(a//b)*y

    g, x, y = bezout(weights[0], weights[1])
    unit, m, n = bezout(g, weights[2])
    v = (m*x, m*y, n)
    assert unit == 1 and sum(a*b for a, b in zip(v, weights)) == 1
    # Explicitly contract the two ends using only the nonzero words.
    def decode(s, t):
        total = 0
        for i, p in enumerate(pairs):
            alpha = tags[3*s+i]
            choices = [sparse(p, b) for b in alpha]
            for j, q in enumerate(pairs):
                beta = tags[3*t+j]
                yc = sum((column(q, b) for b in beta), ())
                for block in product(*choices):
                    xr = sum((r for r, sign in block), ())
                    z = v[i]*prod(sign for r, sign in block)
                    total += z*prod(A[a][b] for a, b in zip(xr, yc))
        return total

    result = [[decode(i, j) for j in range(2)] for i in range(2)]
    assert result == [[1, 0], [0, 1]]
    return dict(weights=weights, coefficients=v, copies=12, result=result)


def cut_indices(k, left):
    right = tuple(i for i in range(k) if i not in left)
    # Most significant bit is the first position.
    def embed(indices):
        return [sum(bit << (k-1-i) for bit, i in zip(w, indices))
                for w in product(range(2), repeat=len(indices))]
    return [[r+c for c in embed(right)] for r in embed(left)]


def flattenings(k):
    return [cut_indices(k, (0,)+L)
            for size in range(k-1) for L in combinations(range(1, k), size)]


def has_rank_two(z, index):
    # Over F_2 two distinct nonzero rows are independent.
    seen = 0
    for row in index:
        y = sum(((z >> j) & 1) << m for m, j in enumerate(row))
        if y:
            if seen and y != seen:
                return True
            seen = y
    return False


def descent():
    three = flattenings(3)
    four = flattenings(4)
    good = [tuple(has_rank_two(a, c) for c in three) for a in range(256)]
    pair = (0, 1)
    tags = [(0, 0), (0, 1), (1, 0)]
    eligible = decoded = checked = 0
    for z in range(1 << 16):
        if not all(has_rank_two(z, c) for c in four):
            continue
        eligible += 1
        a, b = z & 255, z >> 8
        candidates = (a, b, a ^ b)
        H = [[(u >> j) & 1 for j in range(8)] for u in (a, b)]
        col = next(p for p in combinations(range(8), 2) if minor(H, pair, p) % 2)
        for j, beta in enumerate(tags):
            r = 0
            for i, alpha in enumerate(tags):
                multiplier = prod(read4(H, pair, col, u, v) for u, v in zip(alpha, beta))
                if multiplier % 2:
                    r ^= candidates[i]
            assert r == candidates[j]
            decoded += 1
        for c in range(3):
            assert any(good[t][c] for t in candidates)
            checked += 1
    assert eligible > 0 and decoded == checked == 3*eligible
    return dict(binary_tensors=65536, all_cuts_rank_at_least_two=eligible,
                decoded_slices=decoded, remaining_cuts=checked)


if __name__ == "__main__":
    print(json.dumps(dict(four_copy_products=paired_test(), integer=row4_extraction(),
                          four_party=descent()), indent=2))
