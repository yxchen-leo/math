"""Exact verification of the two three-variable lists. Python >= 3.10.
Run with python verify_cubic.py. No libraries outside the standard library.
The ranks are ranks of normals. Whole-space unions are excluded.
"""
from itertools import combinations, product
from math import comb
import json

S = [(3, 3, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (-3, 1, 1),
     (3, -1, 0), (-2, -3, 3), (-2, -3, 1), (-2, 1, 0),
     (-1, 0, 1), (-1, -2, 2), (2, 2, -3), (-1, 2, -1), (2, -2, 1)]


def require(condition, context):
    if not condition:
        raise ValueError(context)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def det(a, b, c):
    return dot(a, cross(b, c))


def small_prime(p, results):
    """Enumerate every one-, two-, and three-plane union over the small field."""
    space = list(product(range(p), repeat=3))
    directions = [a for a in space if any(a) and next(x for x in a if x) == 1]
    planes = [(a, sum(1 << i for i, v in enumerate(space) if dot(a, v) % p == t))
              for a in directions for t in range(p)]
    whole = (1 << len(space))-1
    missed = {2: set(), 3: set()}
    for j in (1, 2, 3):
        for cell in combinations(planes, j):
            complement = whole
            for _, mask in cell:
                complement &= ~mask
            if complement:
                missed[3].add(complement)
                if j < 3 or det(*(row[0] for row in cell)) % p == 0:
                    missed[2].add(complement)
    row = {}
    for r in (2, 3):
        active = set(tuple(t % p for t in x) for x in S[:11+r])
        mask = sum(1 << space.index(v) for v in active)
        require(all(mask & m for m in missed[r]), (p, r, "union covers list"))
        row[r] = {"residues": len(active), "proper_unions": len(missed[r])}
    results[p] = row
    if p == 2:
        return
    # Any candidate must affinely span. Normalize an ordered affine frame.
    frame = (0, 1, 3, 9)
    initial = sum(1 << i for i in frame)
    other = [1 << i for i in range(27) if i not in frame]
    # Fast necessary filter. Two missed parallel lines are the exact
    # complement of a union of three planes of normal rank two.
    families = []
    for d in directions:
        lines = {sum(1 << space.index(tuple((x+t*y) % p for x, y in zip(v, d)))
                     for t in range(3)) for v in space}
        require(len(lines) == 9, "line count")
        require(all((x | y) in missed[2] for x, y in combinations(lines, 2)),
                "line filter")
        families.append(tuple(m for m in lines if not (m & initial)))

    def passes_filter(v):
        for fam in families:
            empty = False
            for m in fam:
                if not (v & m):
                    if empty:
                        return False
                    empty = True
        return True

    for r in (2, 3):
        size = 10 + r
        total = after_filter = 0
        for rest in combinations(other, size-4):
            total += 1
            mask = initial + sum(rest)
            if not passes_filter(mask):
                continue
            after_filter += 1
            require(any(not (mask & m) for m in missed[r]), (r, mask, "lower bound"))
        require(total == comb(23, size-4), "enumeration")
        row[r].update(rejected_size=size, normalized_sets=total,
                      passed_line_filter=after_filter)


def big_prime(p, points, r):
    """p=0 denotes characteristic zero. Three planes cannot fill the space."""
    n = len(points)
    whole = (1 << n)-1

    def nz(x):
        return bool(x % p if p else x)

    def normal(a, b, c):
        return cross(sub(b, a), sub(c, a))

    def determined(mask):
        return any(any(nz(t) for t in normal(*xs))
                   for xs in combinations([v for i, v in enumerate(points) if mask >> i & 1], 3))

    planes = {}
    for a, b, c in combinations(points, 3):
        d = normal(a, b, c)
        if any(nz(t) for t in d):
            m = sum(1 << i for i, v in enumerate(points) if not nz(dot(d, sub(v, a))))
            planes[m] = d
    require(planes and whole not in planes, (p, r, "affine span"))
    # Every plane trace extends to a maximal trace determined by a noncollinear
    # triple. Enumerate triples of these traces, largest sizes first.
    masks = sorted(planes, key=int.bit_count, reverse=True)
    hits = 0
    for i, a in enumerate(masks):
        if 3*a.bit_count() < n:
            break
        for j in range(i+1, len(masks)):
            b = masks[j]
            unfilled = whole & ~(a | b)
            require(unfilled, (p, r, "two planes"))
            if n - a.bit_count() > 2*b.bit_count():
                break
            if unfilled.bit_count() > b.bit_count():
                continue
            for k in range(j+1, len(masks)):
                c = masks[k]
                if c.bit_count() < unfilled.bit_count():
                    break
                if unfilled & ~c:
                    continue
                hits += 1
                require(r == 2 and nz(det(planes[a], planes[b], planes[c])),
                        (p, r, "dependent or unrestricted cover", a, b, c))
                # The points exclusive to each trace force the corresponding
                # original plane of any cover giving rise to this triple.
                require(all(determined(t) for t in (a & ~(b | c), b & ~(a | c), c & ~(a | b))),
                        (p, r, "unforced plane", a, b, c))
    return hits


def partitions(n):
    """All partitions of n labelled points into at most three unlabeled parts."""
    whole = (1 << n)-1
    for first in range(1, whole+1, 2):
        rest = whole ^ first
        if rest == 0:
            yield first, 0, 0
            continue
        top = rest & -rest
        rest ^= top
        submask = rest
        while True:
            yield first, top | submask, rest ^ submask
            if submask == 0:
                break
            submask = (submask-1) & rest


def partition_check(n, r):
    """Independent check in every characteristic larger than three at once."""
    from math import gcd
    # A covering partition makes every within-part affine minor zero.
    g = [0] * (1 << n)
    for q in combinations(range(n), 4):
        a, b, c, d = (S[i] for i in q)
        g[sum(1 << j for j in q)] = abs(det(sub(b, a), sub(c, a), sub(d, a)))
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                g[mask] = gcd(g[mask], g[mask ^ bit])

    def norms(mask):
        for a, b, c in combinations((S[i] for i in range(n) if mask >> i & 1), 3):
            yield cross(sub(b, a), sub(c, a))

    count = survivors = 0
    for x, y, z in partitions(n):
        count += 1
        v = gcd(g[x], g[y], g[z])
        require(v != 0, ("coplanar partition over Q", x, y, z))
        for p in (2, 3):
            while v % p == 0:
                v //= p
        if v == 1:
            continue
        survivors += 1
        if r == 2:
            # The cross products in each part must be multiples of that
            # plane's normal, so every such determinant must vanish as well.
            for a, b, c in product(norms(x), norms(y), norms(z)):
                v = gcd(v, det(a, b, c))
                if v == 1:
                    break
        require(v == 1, ("possible covering prime", v, x, y, z))
    require(count == (3**n+3)//6, ("partition count", n))
    return {"partitions": count, "requiring_normal_test": survivors}


def main():
    result = {}
    for p in (2, 3):
        small_prime(p, result)
    # A nonzero four-point affine determinant stays nonzero above this bound.
    # Thus every set that is coplanar at such p is coplanar over Q as well.
    bound = max(abs(det(sub(b, a), sub(c, a), sub(d, a)))
                for a, b, c, d in combinations(S, 4))
    result["max_absolute_minor"] = bound
    for n in (13, 14):
        big_prime(0, S[:n], 3)
    primes = [p for p in range(5, bound+1) if all(p % a for a in range(2, p))]
    result["checked_primes_at_least_five"] = primes
    result["forced_independent_covers_on_first_13"] = {}
    for p in primes:
        big_prime(p, S, 3)
        count = big_prime(p, S[:13], 2)
        if count:
            result["forced_independent_covers_on_first_13"][p] = count
    result["partition_check"] = {r: partition_check(11+r, r) for r in (2, 3)}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
