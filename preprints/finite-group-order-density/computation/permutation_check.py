"""Independent witnesses on 42 letters for the lower bounds 8/9 and 9/10.

Enumerate a permutation group, using cycle decompositions to compute orders.
Construction in GF(4) is only needed to give five starting permutations.
This file has no dependency on matrix_check.py.
"""
from collections import Counter
from itertools import product
from math import lcm
import json

# Polynomials mod T^2+T+1, in increasing degree starting at the lowest bit.
def times(x, y):
    s = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return (s ^ 7) if s & 4 else s


vectors = [x for x in product(range(4), repeat=3) if any(x)]


def representative(v):
    return min(tuple(times(t, x) for x in v) for t in (1, 2, 3))


points = sorted({representative(x) for x in vectors})
assert len(points) == 21


def transvection(i, j, c):
    # Elementary operation on points and the inverse transpose on lines.
    values = []
    for offset, r, s in ((0, i, j), (21, j, i)):
        for v in points:
            w = list(v)
            w[r] ^= times(c, v[s])
            values.append(offset + points.index(representative(w)))
    return bytes(values)


def swap(unitary):
    # A polarity interchanges the two copies, with or without Frobenius.
    if not unitary:
        return bytes(list(range(21, 42)) + list(range(21)))
    sq = [points.index(tuple(times(x, x) for x in v)) for v in points]
    return bytes([u + 21 for u in sq] + sq)


def generators(unitary=True):
    return (transvection(0, 1, 1), transvection(1, 2, 1),
            transvection(2, 0, 1), transvection(0, 1, 2), swap(unitary))


def order(f):
    k = 1
    seen = [False] * len(f)
    for i in range(len(f)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                length += 1
                j = f[j]
            assert j == i
            k = lcm(k, length)
    return k


def verify(unitary=True):
    identity = bytes(range(42))
    gens = generators(unitary)
    assert all(bytes(sorted(g)) == identity for g in gens)
    # bytes.translate multiplies every group element by a generator on the left.
    multipliers = [g + bytes(range(42, 256)) for g in gens]
    found = {identity}
    stack = [identity]
    half = [Counter(), Counter()]
    while stack:
        f = stack.pop()
        half[f[0] // 21][order(f)] += 1
        for g in multipliers:
            h = f.translate(g)
            if h not in found:
                found.add(h)
                stack.append(h)
    a, b = half
    assert len(found) == 40320
    target = set(range(1, 9)) if unitary else set(range(1, 9)) | {10}
    assert set(a + b) == target
    return dict(subgroup=dict(sorted(a.items())), coset=dict(sorted(b.items())),
                full=dict(sorted((a + b).items())))


def both():
    return dict(unitary=verify(), graph=verify(False))


if __name__ == '__main__':
    print(json.dumps(both(), indent=2))
