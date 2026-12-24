"""Independent finite checks for the ternary orbit and the rank-one list."""
from itertools import product, combinations
from math import gcd
from verify_cubic import S, require, partitions, sub, dot, det
import json


def rank_one():
    pts = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
           (0, 2, 0), (0, 0, 2), (2, 0, -1), (-1, -1, 0)]
    frame = pts[:4]
    for p in (2, 3):
        for v in product(range(p), repeat=3):
            if any(v):
                require(len({dot(v,x) % p for x in pts}) == p, (p, v))
    ct = 0
    for parts in partitions(8):
        rows = []
        for group in parts:
            block = [x for i, x in enumerate(pts) if (group >> i) & 1]
            rows.extend(sub(x,block[0]) for x in block[1:])
        g = gcd(*(det(*c) for c in combinations(rows,3)))
        require(g != 0, ("rank-one partition", parts))
        for p in (2,3):
            while not g % p:
                g //= p
        require(g == 1, ("rank-one prime", parts, g))
        ct += 1
    v5 = list(product(range(5),repeat=3))
    tests = []
    for a in v5:
        if any(a) and next(i for i in a if i) == 1:
            taken = {dot(a,x) % 5 for x in frame}
            if len(taken) < 4:
                tests.append((a, taken))
    tests.sort(key=lambda v:len(v[1]))
    candidates = 0
    for triple in combinations([x for x in v5 if x not in frame],3):
        candidates += 1
        require(any(len(Y | {dot(a,x) % 5 for x in triple}) <= 3 for a,Y in tests), triple)
    return {"partitions_of_eight": ct, "rejected_normalized_sevens": candidates}


def orbit():
    space = list(product(range(3), repeat=3))
    def idx(a):
        return (a[0] % 3)*9 + (a[1] % 3)*3 + a[2] % 3

    def move(i, j):
        return idx([x+y for x,y in zip(space[i],space[j])])

    plus = [[move(i,j) for j in range(27)] for i in range(27)]
    neg = [plus[i][i] for i in range(27)]
    dims = [i for i in range(1,27) if i < neg[i]]
    lines = [tuple({(1<<i) | (1<<plus[i][v]) | (1<<plus[i][neg[v]]) for i in range(27)})
             for v in dims]
    require(len(lines) == 13 and all(len(a) == 9 for a in lines), "parallel families")
    def kakeya(mask):
        for fam in lines:
            for m in fam:
                if m & mask == m:
                    break
            else:
                return False
        return True
    def no_two_missing(mask):
        for fam in lines:
            found = False
            for m in fam:
                if not m & mask:
                    if found:
                        return False
                    found = True
        return True
    def maskof(indices):
        return sum(1 << i for i in indices)

    centered = set()
    for choices in product(*[(i,neg[i]) for i in dims]):
        mask = maskof(choices)
        if kakeya(mask):
            centered.add(mask)
    seed = [idx(sub(x,S[-1])) for x in S[:13]]
    require(maskof(seed) in centered, "explicit list")
    images = set()
    gl = stab = 0
    for a,b,c in product(space[1:],repeat=3):
        if det(a,b,c) % 3 == 0:
            continue
        gl += 1
        m = maskof(idx([dot(space[i],v) for v in (a,b,c)]) for i in seed)
        images.add(m)
        stab += (m == maskof(seed))
    require(images == centered, "linear orbit")
    affine = {maskof(plus[i][v] for i in range(27) if mask >> i & 1)
              for v in range(27) for mask in centered}
    require(len(affine) == 7776, "affine orbit")
    initial = maskof((0,1,3,9))
    other = [1 << i for i in range(27) if not (initial >> i & 1)]
    counts = {}
    for n in (12,13):
        count = found = 0
        for rest in combinations(other,n-4):
            mask = initial + sum(rest)
            count += 1
            k = kakeya(mask)
            t = no_two_missing(mask)
            require(k == t == (mask in affine), (n,mask,k,t))
            found += k
        counts[n] = {"checked": count, "successful": found}
    return {"linear_group_size": gl, "stabilizer_size": stab, "centered": len(centered),
            "affine": len(affine), "normalized": counts}


if __name__ == "__main__":
    print(json.dumps({"rank_one":rank_one(), "ternary":orbit()}, indent=2))
