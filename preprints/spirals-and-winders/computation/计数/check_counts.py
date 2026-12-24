"""Exact tests for the marked finite-group obstruction and the octic example.

Uses only Python's standard library and the sibling galois_test.py.
No identification of Galois groups from numerical approximations is made.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, factorial
from pathlib import Path
import argparse
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from galois_test import identity, compose, inverse, flip, group, update

if not __debug__:
    raise RuntimeError("Assertions are part of the tests. Run without -O.")


def marked(gens, c):
    n = len(c)
    e = identity(n)
    limit = factorial(n)
    H = group(gens, e, limit)
    assert c in H and compose(c, c) == e
    assert {s[0] for s in H} == set(e)
    seq = []
    while True:
        seq.append(len(H))
        N, newgens = update(H, gens, c, e, limit)
        assert N <= H and c in N
        if N == H:
            break
        H, gens = N, newgens
    D, _ = update(H, gens, e, e, limit)
    assert group(list(D) + [c], e, limit) == H
    good = [j for j in e if all(d[j] == j for d in D)]
    real = [j for j in e if c[j] == j]
    assert set(good) & set(real) == {j for j in e if all(r[j] == j for r in H)}
    assert len(good) in (0, n) or gcd(n, len(good)) >= 3
    return dict(level_orders=seq, derived_order=len(D), real=real, in_Pi=good)


def sturm_roots():
    # Low degree first. All divisions are in Q[X].
    a = [-20, 10, -15, 0, 1]
    P = [Q(0)] * 9
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            P[i + j] += x*y
    P[0] -= 450
    seq = [P, [i * x for i, x in enumerate(P) if i]]
    while len(seq[-1]) > 1:
        r, d = seq[-2][:], seq[-1]
        while len(r) >= len(d):
            t = r[-1] / d[-1]
            for i, x in enumerate(d):
                r[i-len(d)] -= x * t
            while r and not r[-1]:
                r.pop()
        assert r
        seq.append([-x for x in r])

    def evaluate(P, z):
        t = Q(0)
        for x in P[::-1]:
            t = t*z + x
        return t

    def variations(z):
        if z in ("+", "-"):
            signs = [(p[-1] * (-1 if z == "-" and len(p) % 2 == 0 else 1)) > 0
                     for p in seq]
        else:
            vals = [evaluate(p, z) for p in seq]
            assert vals[0] != 0
            signs = [t > 0 for t in vals if t != 0]
        return sum(x != y for x, y in zip(signs, signs[1:]))

    intervals = []
    # Each interval is rational. The sign of the internal quartic
    # separates the two factors at a root of P.
    for i in range(-80, 80):
        x, y = Q(i, 10), Q(i+1, 10)
        nr = variations(x) - variations(y)
        assert 0 <= nr <= 1
        if nr:
            for _ in range(4):
                mid = (x+y)/2
                if variations(x)-variations(mid):
                    y = mid
                else:
                    x = mid
            # Replace divisions within the interval by monotone bounds on
            # each term. Split at zero, already a mesh point.
            lo = sum(min(t*x**j, t*y**j) for j, t in enumerate(a))
            hi = sum(max(t*x**j, t*y**j) for j, t in enumerate(a))
            assert lo > 0 or hi < 0
            intervals.append([str(x), str(y), "in P" if hi < 0 else "outside P"])
    assert variations("-") - variations("+") == len(intervals) == 6
    assert sum(row[-1] == "in P" for row in intervals) == 4
    assert {row[-1] for row in intervals if Q(row[0]) >= 0} == {"in P", "outside P"}
    return {"coefficients_ascending": list(map(int, P)), "isolating_intervals": intervals}


def octic():
    # Q(sqrt(2)), a=-20+15sqrt(2); exact sign tests.
    assert 20**2 < 2*15**2 < 24**2
    assert all(not any((x*x-2) % p == 0 for x in range(p)) for p in (3, 5))
    assert (-20) % 5 == 15 % 5 == 0 and ((-20)//5 % 5, 15//5 % 5) != (0, 0)
    # The cubic resolvent modulo 3 is Y^3 - Y - 1. Use t^2=2 in F_9.
    assert (-20) % 3 == 1 and 15 % 3 == 0
    for x, y in product(range(3), repeat=2):
        assert ((x**3 - x - 1) % 3, (2*y**3 - y) % 3) != (0, 0)
    # The image on the bad block is S4, and c is supported entirely on it.
    # Its conjugates give all transpositions there; the block exchange
    # supplies S4 on the other block. Thus the full group is S4 wr C2.
    gens = [flip(8, j, j+1) for j in range(3)] + [(4,5,6,7,0,1,2,3)]
    result = marked(gens, flip(8, 6, 7))
    assert result["level_orders"][0] == 2*24**2
    assert result["real"] == list(range(6)) and result["in_Pi"] == list(range(4))
    return {**sturm_roots(), "numbering": "good 0..3, bad real 4..5, bad nonreal 6..7",
            **result}


def representatives(n):
    """Enumerate all subgroups up to S_n conjugacy by adjoining one element.

    Known subgroups are closed under all conjugations by adjacent swaps.
    When extending H, taking one representative per right coset H*s
    suffices. Every subgroup has a chain obtained by adjoining elements.
    """
    E = identity(n)
    syms = list(permutations(E))
    idx = {s: i for i, s in enumerate(syms)}
    mul = [[idx[compose(s, t)] for t in syms] for s in syms]
    swaps = [idx[flip(n, i, i+1)] for i in range(n-1)]
    conjugators = [[mul[s][mul[t][s]] for t in range(len(syms))] for s in swaps]

    def extend(H, gens, j):
        A, active = set(H), list(H)
        for x in active:
            for s in (*gens, j):
                y = mul[s][x]
                if y not in A:
                    active.append(y)
                    A.add(y)
        return frozenset(A)

    reps = [(frozenset([0]), ())]
    seen = {reps[0][0]}
    for H, gens in reps:
        yield tuple(syms[j] for j in gens), tuple(syms[j] for j in sorted(H))
        skip = set(H)
        for j in range(len(syms)):
            if j in skip:
                continue
            skip.update(mul[h][j] for h in H)
            K = extend(H, gens, j)
            if K in seen:
                continue
            reps.append((K, (*gens, j)))
            seen.add(K)
            orbit = [K]
            for M in orbit:
                for u in conjugators:
                    N = frozenset(u[t] for t in M)
                    if N not in seen:
                        seen.add(N)
                        orbit.append(N)


def small(n):
    cnt = 0
    trans = 0
    pairs = 0
    by_g = {}
    for gens, H in representatives(n):
        cnt += 1
        if len({s[0] for s in H}) < n:
            continue
        trans += 1
        assert group(gens, identity(n), factorial(n)) == set(H)
        unseen = set(H)
        for c in H:
            if c not in unseen or compose(c, c) != identity(n):
                continue
            unseen.difference_update(compose(compose(s, c), inverse(s)) for s in H)
            result = marked(gens, c)
            g = len(result["in_Pi"])
            by_g[g] = by_g.get(g, 0) + 1
            pairs += 1
    assert trans == [0, 1, 1, 2, 5, 5, 16][n]
    return dict(degree=n, subgroups_up_to_conjugacy=cnt, transitive=trans,
                marked_actions=pairs, distribution=dict(sorted(by_g.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, choices=range(1,7), default=6)
    args = parser.parse_args()
    print(json.dumps(dict(octic=octic(), actions=[small(n) for n in range(1, args.degree+1)]),
                     indent=2))
