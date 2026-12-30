"""Reproduce the two finite exclusions used in the proof of OEIS A396785.

Only Python's standard library is needed. This is an independent check for a
reader. The formal proof has its own kernel-checked certificates.
"""
from functools import cache
from math import gcd, isqrt

GAPS = ((2, 1), (3, 3), (4, 6))


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d * d != n:
                yield n // d


def two_part(x):
    assert x > 0
    return x & (-x)


def cap(k, r):
    return (2*k + r) * two_part(13*k + r)


def entry(k, offset, g, j, t):
    m = g * (t*g + j)
    assert m <= 2**64
    v = two_part(m)
    return gcd(2*k + offset + t*g, m // v) * gcd(13*k + offset + t*g, v)


@cache
def parents(k, r, h):
    found = []
    for j, t in GAPS:
        at = r + j
        for g in divisors(cap(k, at)):
            if g <= 1 or entry(k, at, g, j, t) != g*h:
                continue
            if all(entry(k, at, g, i, u) == g for i, u in GAPS if i < j):
                found.append((k, at, g))
    return tuple(found)


def check():
    wide_hits = [
        (a, g, j) for a in range(1, 301)
        for g in divisors(cap(1, a))
        for j, t in GAPS
        if t*g + j > 100*a and (t*g + j) % a == 0
    ]
    print("Wide candidates", len(wide_hits))
    assert not wide_hits
    states = {(k, 0, k) for k in range(2, 101)}
    print("Depth / distinct multipliers k / distinct states (k,r,h)")
    for depth in range(19):
        ks = sorted({k for k, r, h in states})
        print(depth, len(ks), len(states))
        if depth == 1:
            print("k surviving the first step", *ks)
        if depth == 17:
            print("Last nonempty level", sorted(states))
        states = {s for x in states for s in parents(*x)} if depth < 18 else states
    assert not states


if __name__ == "__main__":
    check()
