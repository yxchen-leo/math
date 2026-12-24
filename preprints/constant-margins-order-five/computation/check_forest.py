"""Exact checks for MO198423. Python 3.10+ only. No network or input files."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from math import comb, prod, factorial
import json


def compositions(n, bounds):
    if not bounds:
        if n == 0:
            yield ()
        return
    for j in range(max(0, n - sum(bounds[1:])), min(n, bounds[0]) + 1):
        for r in compositions(n - j, bounds[1:]):
            yield (j,) + r


def matrices(n, b, cols=None):
    if not b:
        if not any(cols or ()):
            yield ()
        return
    if cols is None:
        cols = (n,) * len(b)
    for row in compositions(n, tuple(map(min, b[0], cols))):
        for rest in matrices(n, b[1:], tuple(map(int.__sub__, cols, row))):
            yield (row,) + rest


def iso(b):
    # Rows may be sorted after the columns have been chosen.
    return min(tuple(sorted(tuple(r[j] for j in order) for r in b))
               for order in permutations(range(len(b))))


def components(b):
    k = len(b)
    labels = list(range(2 * k))
    for i, row in enumerate(b):
        for j, w in enumerate(row):
            if w:
                u, v = labels[i], labels[k+j]
                labels = [u if x == v else x for x in labels]
    return [tuple(i for i, z in enumerate(labels) if z == val)
            for val in sorted(set(labels))]


def forest(k, edges):
    root = list(range(2*k))
    for i, j in edges:
        u, v = root[i], root[k+j]
        if u == v:
            return False
        root = [u if x == v else x for x in root]
    return True


def classify(b):
    k = len(b)
    cuts = []
    for component in components(b):
        edges = [(i, j) for i in component if i < k for j in range(k) if b[i][j] >= 2]
        if forest(k, edges):
            continue
        for vertex in component:
            remaining = [(i, j) for i, j in edges if vertex not in (i, k+j)]
            if forest(k, remaining):
                cuts.append(tuple(e for e in edges if e not in remaining))
                break
        else:
            return 'outside', []
    return ('one_vertex' if cuts else 'forest'), cuts


@cache
def local(n, m, b, a):
    c = comb(n, m)
    weight = Q(comb(b, a), comb(n-b, m-a))
    # If a group at a vertex is omitted, h_b(a)/binom(b,a) remains.
    omit = Q(comb(n-b, m-a), c)
    return weight, omit


def c_value(n, b):
    k = len(b)
    return Q(prod(factorial(n-x) for row in b for x in row),
             prod(factorial(x) for row in b for x in row)) * (Q(factorial(n))**(2*k-k*k))


def evaluate(b, m):
    k, n = len(b), sum(b[0])
    assert k and all(sum(row) == n for row in (*b, *zip(*b))) and 0 < m < n
    kind, cuts = classify(b)
    total = Q(0)
    omitted = Q(0)
    c = c_value(n, b)
    cnt = 0
    for a in matrices(m, b):
        r = tuple(tuple(x-y for x, y in zip(v, u)) for v, u in zip(b, a))
        w = Q(comb(n, m)) ** (k*k - 2*k)
        for i in range(k):
            for j in range(k):
                w *= local(n, m, b[i][j], a[i][j])[0]
        assert w == c_value(m, a) * c_value(n-m, r) / c
        s = w
        for star in cuts:
            s *= comb(sum(b[i][j] for i, j in star), sum(a[i][j] for i, j in star))
            s *= prod(local(n, m, b[i][j], a[i][j])[1] for i, j in star)
        assert 0 < s <= w
        total += w
        omitted += s
        cnt += 1
    assert cnt and total >= omitted >= 1
    return dict(kind=kind, full=str(total), after_omission=str(omitted),
                terms=cnt, omitted_groups=cuts)


def main():
    count, mult, detail = Counter(), Counter(), []
    tested_assignments = 0
    for k, upper in [(1, 10), (2, 11), (3, 10), (4, 5)]:
        for n in range(2, upper+1):
            reps = Counter(iso(b) for b in matrices(n, ((n,)*k,)*k))
            for b, multiplicity in reps.items():
                for m in range(1, n//2 + 1):
                    r = evaluate(b, m)
                    count[r['kind']] += 1
                    mult[r['kind']] += multiplicity * (1 if 2*m == n else 2)
                    tested_assignments += r['terms']
            detail.append(dict(k=k, n=n, labeled=sum(reps.values()), orbits=len(reps)))
    cases = [
        (1, ((1,1,1),)*3),
        (3, ((5,1,1),(1,5,1),(1,1,5))),
        (3, ((4,2,1),(2,4,1),(1,1,5))),
        (3, ((3,3,3),)*3),
        (3, ((1,3,3,0),(3,0,1,3),(3,1,0,3),(0,3,3,1))),
        (3, ((5,2,0,0),(2,4,1,0),(0,1,5,1),(0,0,1,6))),
        (4, ((4,4,1,0,0),(4,4,0,1,0),(1,0,4,0,4),(0,1,0,8,0),(0,0,4,0,5))),
        (3, ((4,3,0,0),(3,4,0,0),(0,0,4,3),(0,0,3,4))),
        (4, ((6,3,0,0,0),(3,5,1,0,0),(0,1,7,1,0),(0,0,1,5,3),(0,0,0,3,6)))
    ]
    examples = [dict(M=m, B=b, **evaluate(b, m)) for m,b in cases]
    assert examples[0]['full']=='81/32'
    assert examples[3]['full']=='253038303/62500000'
    print(json.dumps(dict(
        tested_orbits_with_m=count, all_labeled_with_complement=mult,
        terms_checked_before_examples=tested_assignments,
        examples=examples, orbit_counts=detail), indent=2))


if __name__ == '__main__':
    main()
