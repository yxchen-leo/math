"""Integral support tests for the multilinear determinant coefficient map.

We compress proportional rows by signed row additions and certify that
the surviving rows have disjoint supports with a unit in each. The test
therefore checks every nonzero Smith factor, without using a numerical
rank threshold. Python 3.10+.
"""

from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
import json
import sys


def columns(m):
    for p in permutations(range(m)):
        inv = sum(y < x for i, x in enumerate(p) for y in p[i+1:])
        yield p, (-1)**inv


def multiply(m, n):
    for variables in product(range(n), repeat=m):
        yield variables + (tuple(sorted(variables)),), 1


def coefficients(m, n):
    for p, a in columns(m):
        for v, b in multiply(m, n):
            yield p + v, a*b


def check(entries, length, selected, expected):
    # selected contains the leg indices on the row side of this cut.
    rows = {}
    rest = tuple(i for i in range(length) if i not in selected)
    weight = 0
    for index, value in entries:
        assert len(index) == length and abs(value) == 1
        row = tuple(index[i] for i in selected)
        col = tuple(index[i] for i in rest)
        data = rows.setdefault(row, {})
        assert col not in data
        data[col] = value
        weight += value*value

    occupied = set()
    pivots = []
    classes = set()
    for data in rows.values():
        pivot = min(data)
        signature = tuple(sorted((i, c*data[pivot]) for i, c in data.items()))
        if signature in classes:
            continue
        assert data.keys().isdisjoint(occupied)
        occupied.update(data)
        pivots.append(pivot)
        classes.add(signature)
    assert len(pivots) == len(set(pivots)) == expected
    return weight


def bits(m):
    return [tuple(i for i in range(m) if (mask >> i) & 1) for mask in range(1 << m)]


def main():
    result = {"full": [], "permutation": [], "multiplication": []}
    for m in range(1, 4):
        n = m*m
        ranks = []
        # Put the coefficient leg on the column side. Complementary cuts transpose.
        entries = list(coefficients(m, n))
        for cut in bits(2*m):
            t = sum(i < m for i in cut)
            u = len(cut)-t
            rank = comb(m, t)*comb(n+u-1, u)
            assert check(entries, 2*m+1, cut, rank) == factorial(m)*n**m
            ranks.append(rank)
        result["full"].append(dict(m=m, n=n, ranks=ranks))

    for m in range(1, 8):
        entries = list(columns(m))
        for cut in bits(m):
            assert check(entries, m, cut, comb(m, len(cut))) == factorial(m)
        result["permutation"].append(dict(m=m, checked=2**m))

    for m, n in [(2, 3), (3, 4), (4, 5), (4, 9), (5, 4), (6, 3)]:
        entries = list(multiply(m, n))
        for cut in bits(m):
            rank = comb(n+len(cut)-1, len(cut))
            assert check(entries, m+1, cut, rank) == n**m
        result["multiplication"].append(dict(m=m, n=n, checked=2**m))
    print("Full cuts", sum(len(item["ranks"]) for item in result["full"]))
    for label in ("permutation", "multiplication"):
        print(label, sum(item["checked"] for item in result[label]))
    if "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_bytes((json.dumps(result, indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
