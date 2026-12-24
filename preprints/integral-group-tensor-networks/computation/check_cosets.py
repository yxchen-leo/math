"""Independent checks for the non-normal translation bound (Python 3.10+)."""
from itertools import permutations, product
from fractions import Fraction
from math import isqrt
import json

if not __debug__:
    raise SystemExit('Turn on Python assertions.')


def even(x):
    return sum(a > b for i, a in enumerate(x) for b in x[i+1:]) % 2 == 0


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def exact_rank(rows):
    pivots = {}
    for row in rows:
        vec = {i: Fraction(1) for i in row}
        while vec:
            a = min(vec)
            x = vec[a]
            if a not in pivots:
                pivots[a] = {i: v/x for i, v in vec.items()}
                break
            for i, v in pivots[a].items():
                t = vec.get(i, 0) - x*v
                if t:
                    vec[i] = t
                elif i in vec:
                    del vec[i]
    return len(pivots)


def ordered_ranks(H):
    one = tuple(range(len(H[0])))
    h = len(H)
    def idx(g):
        return H.index(g)
    table = [[idx(mul(g, t)) for t in H] for g in H]
    inverse = [idx(inv(g)) for g in H]
    cuts = ((0,), (1,), (2,), (3,), (0, 2), (0, 1), (0, 3))
    rows = [{ } for _ in cuts]
    valid = 0
    elements = range(h)
    for x in product(elements, repeat=4):
        a, b, c, d = x
        z = table[inverse[a]][c]
        witness = table[b][z] == d
        constraint = table[table[z][inverse[d]]][b] == idx(one)
        assert witness == constraint
        if not witness:
            continue
        valid += 1
        for j, U in enumerate(cuts):
            row = tuple(x[i] for i in U)
            col = tuple(x[i] for i in range(4) if i not in U)
            rows[j].setdefault(row, []).append(col)
    assert valid == h**3
    ranks = [exact_rank(z.values()) for z in rows]
    assert ranks == [h]*6 + [84 if h == 12 else 18]
    return dict(h=h, tuple_count=h**4, valid=valid, rational_ranks=ranks)


def main():
    G = [x for x in permutations(range(6)) if even(x)]
    H = [x for x in G if x[4:] == (4, 5)]
    assert len(H) == 12 and len(G) == 360
    words = {}
    reps = []
    for x in G:
        if x in words:
            continue
        reps.append(x)
        for t in H:
            y = mul(x, t)
            assert y not in words
            words[y] = (x, t)
    assert len(reps) == 30 and len(words) == 360
    assert any(mul(mul(x, t), inv(x)) not in H for x in G for t in H)
    # For every ordered pair the coset-and-offset rule is equivalent to
    # admitting exactly the original right displacement in H.
    good = 0
    for a, c in product(G, repeat=2):
        z = mul(inv(a), c)
        ra, ta = words[a]
        rc, tc = words[c]
        assert (z in H) == (ra == rc)
        if ra == rc:
            assert z == mul(inv(ta), tc)
            good += 1
    assert good == 360*12
    assert 7**2 < 2*5**2
    left, right = 4**10 * 30**4, 9**10 * 3**5
    assert left > right
    # Optional tighter enclosure for sqrt(2), using only integer comparisons.
    num, den = isqrt(2*1000**2), 1000
    assert num**2 < 2*den**2 < (num+1)**2
    result = dict(ambient='A6', subgroup='A4', all_pairs=360**2,
                  same_coset_pairs=good, index=30, lower_bound_check=[left, right],
                  at_least=4, S3=ordered_ranks(list(permutations(range(3)))),
                  A4=ordered_ranks(H))
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
