"""Incidence checks for the squared-gap formula. Standard library only.
Run with Python 3.10+ from the computations directory, no network.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt
import json


def gram(rows):
    return [[len(a & b) for b in rows] for a in rows]


def check(design, k, name):
    v = k * k - k + 1
    assert len(design) == v
    assert set.union(*design) == set(range(v))
    assert all(len(row) == k for row in design)
    tr = [{i for i in range(v) if j in design[i]} for j in range(v)]
    want = [[(k if i == j else 1) for j in range(v)] for i in range(v)]
    assert gram(design) == want == gram(tr)
    # Each normalized indicator cross product gives the incidence matrix / k.
    # NN^t=(k-1)I+J implies two squared cosines with the listed multiplicities.
    a = Q(k - 1, k * k)
    c = Q(1, k)
    second = (1 + (v - 1) * a * a) / v
    assert (1 + (v-1) * a) / v == c
    assert second == c*c*(2-c)
    assert 1-a == 1-c*(1-c)
    return dict(case=name, k=k, v=v, first=str(c), second=str(second),
                squared_cosines=[["1", 1], [str(a), v - 1]], squared_gap=str(1-a))


def triangle():
    elems = list(permutations(range(3)))
    rows = [{i for i,g in enumerate(elems) if g[0] == j} for j in range(3)]
    cols = [{i for i,g in enumerate(elems) if g[1] == j} for j in range(3)]
    assert all(len(z)==2 for z in rows+cols)
    out = check([{j for j,c in enumerate(cols) if r&c} for r in rows], 2, "S3")
    assert all(len(a&b)==int(i!=j) for i,a in enumerate(rows) for j,b in enumerate(cols))
    return dict(**out, group_order=6, block_size=2)


def plane(q):
    assert q >= 2 and not any(q % i == 0 for i in range(2, isqrt(q)+1))
    v = [(1,i,j) for i in range(q) for j in range(q)]+[(0,1,i) for i in range(q)]+[(0,0,1)]
    design = [{j for j,m in enumerate(v) if sum(x*y for x,y in zip(p,m))%q == 0} for p in v]
    out = check(design, q+1, f"PG(2,{q})")
    if q == 2:
        # Columns of a group element are the images of the standard basis.
        # v[i] is the image of e_1. The image of <e_1,e_2> is specified by l.
        matrices = [(i,j,k) for i,j,k in product(range(7),repeat=3)
                    if not (design[i]&design[j]&design[k])]
        assert len(matrices) == 168
        counts = [[0 for j in v] for i in v]
        for i,j,k in matrices:
            l, = design[i] & design[j]
            counts[i][l] += 1
        assert counts == [[8*int(j in design[i]) for j in range(7)] for i in range(7)]
        assert all(sum(z)==24 for z in counts)
        out.update(group_order=168, block_size=24, flag_fiber=8)
    return out


def main():
    cases = [triangle()]+[plane(p) for p in (2,3,5,7,11,13,17,19)]
    assert [z["squared_gap"] for z in cases[:3]] == ["3/4","7/9","13/16"]
    print(json.dumps(cases, indent=2))


if __name__ == "__main__":
    main()
