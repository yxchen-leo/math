"""Necessary incidence conditions for Erdős 506, orders 9 through 12.

Run with Python 3.10+ (no dependencies). See README.md for proofs, references,
and the final geometric exclusions. A returned candidate need not be realizable.
All rejections use integers. A truncated search always RETAINS its branch.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb

ZERO = (0, 0, 0, 0)
SIZES = (4, 5, 6, 7)           # coplanar points on the sphere
LINES = (3, 4, 5, 6)           # collinear points in a projection
PAIRS = (3, 6, 10, 15)
TRIPLES = (1, 4, 10, 20)
F = (0, 0, 0, 0, 3, 5, 8, 11, 17, 25, 33, 41, 51)
# Cuntz, arXiv:1108.3000, p. 15. Pencils and near-pencils are handled first.
SIMPLICIAL = {
    6: {(3, 4, 0, 0, 0)}, 7: {(3, 6, 0, 0, 0)}, 8: {(4, 6, 1, 0, 0)},
    9: {(6, 4, 3, 0, 0)}, 10: {(5, 10, 0, 1, 0), (6, 7, 3, 0, 0)},
    11: {(7, 8, 4, 0, 0)},
    12: {(6, 15, 0, 0, 1), (8, 10, 3, 1, 0), (9, 7, 6, 0, 0)},
}


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def mul(a, b):
    return tuple(x*y for x, y in zip(a, b))


def dot(a, b):
    return sum(mul(a, b))


def within(bounds):
    return product(*(range(x+1) for x in bounds))


@cache
def delete(a, b):
    """Delete a point incident with b of the blocks counted by a."""
    return add(sub(a, b), b[1:]+(0,))


def largest(t):
    return max((k for k, x in zip(LINES, t) if x), default=2)


def arrangement(q, t):
    """Necessary tests on q planar points with line counts t3 through t6."""
    k = largest(t)
    ordinary = comb(q, 2)-dot(t, PAIRS)
    if k > q or ordinary < 0:
        return False
    if k >= q-1:
        return (q == 3 and k == 2) or sum(t) == 1
    defect = ordinary-3-dot(t, (0, 1, 2, 3))
    if defect < 0 or (q % 2 == 0 and defect == 1):
        return False
    if defect == 0 and q >= 6 and (ordinary, *t) not in SIMPLICIAL[q]:
        return False
    if 3*k <= 2*q and 3*(2*ordinary+dot(t, LINES)) < q*(q+3):
        return False
    if q >= 8 and 13*ordinary < 6*q:
        return False
    sizes = sorted([i for i, x in zip(LINES, t) for _ in range(x)], reverse=True)
    if any(sum(sizes[:i])-comb(i, 2) > q for i in range(1, len(sizes)+1)):
        return False
    return len(sizes) < 2 or ordinary+sum(t)-2 >= (sizes[0]-1)*(sizes[1]-1)


def line_tables():
    """For each count vector, keep possible incident line counts at a point."""
    table = {2: {ZERO: [ZERO]}}
    costs = (2, 3, 4, 5)
    for q in range(3, 13):
        table[q] = {}
        for t in within(tuple(comb(q, 2)//j for j in PAIRS)):
            if not arrangement(q, t):
                continue
            caps = tuple(min(x, (q-1)//j) for x, j in zip(t, costs))
            rows = [g for g in within(caps)
                    if dot(g, costs) < q and delete(t, g) in table[q-1]]
            if rows and all(q*min(col) <= s <= q*max(col)
                            for col, s in zip(zip(*rows), mul(t, LINES))):
                table[q][t] = rows
    return table


LINE = line_tables()


def extend(v):
    # Extra linear coordinates help bound sums. They never change an equality.
    a, b, c, d, e, f, g, h = v
    return v + (-315*a-756*b-1330*c-2040*d+175*e+336*f+490*g+640*h,
                3*a+7*b+12*c+18*d, 3*a+7*b+12*c+18*d-3*e-4*f-5*g-6*h,
                2*a+5*b+9*c+14*d)


def possible(rows, count, target, budget=1000):
    """False proves target is not a sum of count rows, allowing repetitions."""
    if not rows:
        return False
    if len(target) == 8:
        rows = sorted(set(map(extend, rows)), key=lambda v: (v[8], v))
        target = extend(target)
    else:
        rows = sorted(set(rows))
    lo, hi = [rows[0]], [rows[0]]
    for v in rows[1:]:
        lo.append(tuple(map(min, v, lo[-1])))
        hi.append(tuple(map(max, v, hi[-1])))

    @cache
    def visit(i, n, t):
        nonlocal budget
        budget -= 1
        if budget < 0:
            return True  # no exclusion on a resource limit
        if n == 0:
            return not any(t)
        if any(x*n > z or y*n < z for x, y, z in zip(lo[i], hi[i], t)):
            return False
        return i == 0 or visit(i-1, n, t) or visit(i, n-1, sub(t, rows[i]))

    ans = visit(len(rows)-1, count, target)
    visit.cache_clear()
    return ans


def balance(rows, n, target, budget):
    return (possible([v[:4] for v in rows], n, target[:4], budget)
            and possible([v[4:] for v in rows], n, target[4:], budget)
            and possible(rows, n, target, budget))


@cache
def circles(n, a, b):
    return comb(n, 3)-dot(a, (3, 9, 19, 34))+dot(b, (2, 5, 9, 14))


@cache
def line_bound(n, b):
    return max([0]+[r*comb(k, 2)-comb(r, 2)*(k//2)
                    for k, x in zip(LINES, b) if x and (r := n-k) > 0])


def circle_bound(n, c):
    return max([0]+[1+r*comb(k, 2)-comb(r+1, 2)*(k//2)
                    for k, x in zip(SIZES, c) if x and (r := n-k) > 0])


@cache
def summed(N, a):
    """Sum the ordinary-line, Melchior and Langer tests over all N poles."""
    q = N-1
    t = mul(a, SIZES)
    ordinary = N*comb(q, 2)-dot(t, PAIRS)
    if ordinary < 3*N+dot(t, (0, 1, 2, 3)) or (q >= 8 and 13*ordinary < 6*N*q):
        return False
    return 3*largest(a) > 2*q or 3*(2*ordinary+dot(t, LINES)) >= N*q*(q+3)


# GOOD[N][a] contains all pole vectors that have survived for an N-point sphere.
GOOD = {3: {ZERO: {ZERO}}}


def admissible_row(n, a, b):
    c = sub(a, b)
    if min(c) < 0 or delete(a, b) not in GOOD[n]:
        return False
    if n < 4 or largest(b) == n or largest(c)+1 == n:
        return True
    # Used only AFTER establishing the lower bound at order n.
    return circles(n, a, b) >= max(F[n], line_bound(n, b), circle_bound(n, c))


def target(a, b):
    return sub(mul(a, SIZES), b)+mul(b, LINES)


def links(n, a, b, poles):
    """v = (h,g) records another pole and the blocks common to both poles."""
    left = GOOD[n][delete(a, b)]
    for h in poles:
        right = GOOD[n][delete(a, h)]
        for g in LINE[n][b]:
            if (g in LINE[n][h] and delete(h, g) in left and delete(b, g) in right):
                yield h+g


def prune(n, a, poles, table=False):
    if not poles or not possible(poles, n+1, mul(a, SIZES)):
        return {}
    # Skip expensive optional tests when populating a large auxiliary table.
    if table and n >= 10 and len(poles) > 17:
        return dict.fromkeys(poles)
    saved = {}
    while poles:
        nxt = {}
        for b in poles:
            if table and n >= 10 and circles(n, a, b) > F[n]+4:
                nxt[b] = None
                continue
            if b not in saved:
                saved[b] = list(links(n, a, b, poles))
            rows = [v for v in saved[b] if v[:4] in poles]
            if (n >= 10 and len(rows) > 40) or balance(rows, n, target(a, b),
                                                       3500 if n <= 9 else 250):
                nxt[b] = rows
        if len(nxt) == len(poles):
            return nxt
        poles = set(nxt)
    return {}


def build(N):
    n = N-1
    parents = set()
    for child in GOOD[n]:
        for b in LINE[n]:
            remainder = sub(child, b[1:]+(0,))
            if min(remainder) >= 0:
                parents.add(add(remainder, b))
    table = GOOD[N] = {}
    for a in sorted(parents):
        if N >= 8 and largest(a)+1 <= N-2 and not summed(N, a):
            continue
        poles = {b for b in LINE[n] if admissible_row(n, a, b)}
        kept = prune(n, a, poles, table=True)
        if kept:
            table[a] = set(kept)
    print(f"Sphere size {N}: {len(table)} possible vectors", flush=True)

def roots(n):
    # Larger lines and circles are already excluded by the two pencil bounds.
    for k in range(7, n):
        r = n-k
        assert 1+r*comb(k, 2)-comb(r+1, 2)*(k//2) >= F[n]
    for b in LINE[n]:
        if line_bound(n, b) >= F[n]:
            continue
        rem = comb(n, 3)-dot(b, TRIPLES)
        for z in range(rem//20+1):
            for y in range((rem-20*z)//10+1):
                for x in range((rem-20*z-10*y)//4+1):
                    c3 = rem-20*z-10*y-4*x
                    total = c3+x+y+z
                    if total >= F[n] or total < line_bound(n, b):
                        continue
                    c = (x, y, z, 0)
                    if total < circle_bound(n, c):
                        continue
                    a = add(b, c)
                    assert circles(n, a, b) == total
                    if summed(n+1, a) and summed(n, delete(a, b)):
                        yield a, b


def search(n):
    candidates = sorted(roots(n))
    print(f"Order {n}: {len(candidates)} initial candidates", flush=True)
    for a, b in candidates:
        if delete(a, b) not in GOOD[n]:
            continue
        # Take a pole minimizing the circle count on this sphere.
        c = circles(n, a, b)
        poles = {h for h in LINE[n] if min(sub(a, h)) >= 0
                 and circles(n, a, h) >= max(c, line_bound(n, h))
                 and delete(a, h) in GOOD[n] and summed(n, delete(a, h))}
        t = target(a, b)
        if not balance(list(links(n, a, b, poles)), n, t, 800):
            continue
        rows = prune(n, a, poles).get(b, [])
        if not balance(rows, n, t, 8000):
            continue
        rows = [r for r in rows if balance(rows, n-1, sub(t, r), 3500)]
        if balance(rows, n, t, 8000):
            yield a, b, sorted(rows)


def populations(rows, n, t):
    """All multiplicity vectors of n rows summing to t."""
    if n == 0:
        if not any(t):
            yield (0,)*len(rows)
        return
    if not rows or any(not min(col)*n <= u <= max(col)*n for col, u in zip(zip(*rows), t)):
        return
    for m in range(n+1):
        for rest in populations(rows[1:], n-m, sub(t, tuple(m*x for x in rows[0]))):
            yield (m,)+rest


def intersections(a, b, rows, counts):
    # At a point, g counts lines. h-g counts circles. Bound pair intersections.
    totals = sub(a, b)+b
    marks = [sub(v[:4], v[4:])+v[4:] for v in rows]
    for j in range(8):
        for k in range(j, 8):
            bound = 1 if j >= 4 else 2
            if j == k:
                if sum(x*comb(d[j], 2) for x, d in zip(counts, marks)) > bound*comb(totals[j], 2):
                    return False
            elif sum(x*d[j]*d[k] for x, d in zip(counts, marks)) > bound*totals[j]*totals[k]:
                return False
    return True


def pair_options(n, a, b, v, w):
    """d counts planes shared by p,y. e counts those also containing the pole."""
    h, g, H, G = v[:4], v[4:], w[:4], w[4:]
    for e in [ZERO]+[tuple(int(j == i) for j in range(4)) for i in range(4)]:
        if min(sub(g, e)+sub(G, e)+sub(add(b, e), add(g, G))) < 0:
            continue
        if (delete(g, e) not in LINE[n-1][delete(b, G)]
                or delete(G, e) not in LINE[n-1][delete(b, g)]):
            continue
        for d in LINE[n][h]:
            if d not in LINE[n][H]:
                continue
            f, u, U = sub(d, e), sub(h, g), sub(H, G)
            if min(f+sub(u, f)+sub(U, f)+sub(add(sub(a, b), f), add(u, U))) < 0:
                continue
            if (delete(d, e) not in LINE[n-1][delete(h, g)]
                    or delete(d, e) not in LINE[n-1][delete(H, G)]
                    or delete(G, e) not in LINE[n-1][delete(H, d)]
                    or delete(g, e) not in LINE[n-1][delete(h, d)]):
                continue
            yield d+e


def pair_balance(n, a, b, rows, counts):
    indices = [i for i, m in enumerate(counts) if m]
    for i in indices:
        v = rows[i]
        h, g = v[:4], v[4:]
        options = [r+tuple(int(j == k) for k in indices)
                   for j in indices if counts[j] > int(i == j)
                   for r in pair_options(n, a, b, v, rows[j])]
        t = (sub(mul(h, LINES), g)+mul(g, (2, 3, 4, 5))
             + tuple(counts[k]-int(i == k) for k in indices))
        if not possible(options, n-1, t, 25000):
            return False
    return True


def check_eleven_lines():
    """A simplicial 11-point configuration with a 6-point cap (有限计数.md §5).
    Four 4-lines have 16 incidences. The three possible intersection patterns
    are the complete graph, the graph missing an edge, or one triple vertex.
    """
    cases = [
        [(0,1,2,6), (0,3,4,7), (1,3,5,8), (2,4,5,9)],
        [(0,1,2,5), (0,3,4,6), (1,3,7,8), (2,4,9,10)],
        [(0,1,4,5), (0,2,6,7), (0,3,8,9), (1,2,3,10)],
    ]
    vertices = range(11)
    survivors = 0
    for lines in cases:
        degrees = Counter(i for block in lines for i in block)
        free = set(combinations(vertices, 2))
        for block in lines:
            free.difference_update(combinations(block, 2))

        def enumerate_triples(pairs, choices, left):
            if not left:
                ordinary = Counter(i for e in pairs for i in e)
                # Twice the degree in spanned lines is 10 + ordinary - four-lines.
                if sorted(10+ordinary[i]-degrees[i] for i in vertices) == [8]*4+[10]*4+[12]*3:
                    yield pairs
                return
            for i, edges in enumerate(choices):
                remaining = [t for t in choices[i+1:] if not t & edges]
                if len(remaining) >= left-1:
                    yield from enumerate_triples(pairs-edges, remaining, left-1)

        for subset in combinations(vertices, 6):
            gamma = set(subset)
            if not all(len(gamma.intersection(block)) == 2 for block in lines):
                continue
            choices = [set(combinations(t, 2)) for t in combinations(vertices, 3)
                       if not set(t) <= gamma and set(combinations(t, 2)) <= free]
            for _ in enumerate_triples(free, choices, 8):
                survivors += 1
                assert sorted(degrees[i] for i in vertices if i not in gamma) == [0,2,2,2,2]
    print("Marked 11-point arrangements in the three fixed labellings:", survivors)


def finish(n, a, b, rows, counts):
    active = [r for r, m in zip(rows, counts) for _ in range(m)]
    degrees = [sub(r[:4], r[4:]) for r in active]
    c = sub(a, b)
    if n == 10 and c == (20, 2, 0, 0) and b == (10, 0, 0, 0):
        assert all(d[1] == 1 and v[4] == 3 for d, v in zip(degrees, active))
        return "two pentagons"
    if n == 10 and c == (19, 0, 1, 0) and b == (12, 0, 0, 0):
        assert all(v[4] == (4 if d[2] else 3) for d, v in zip(degrees, active))
        return "six-point involutions"
    if n == 12 and c[1] == 11:
        ds = [d[1] for d in degrees]
        assert ds.count(6) > min(ds) and min(ds) == 3
        return "five-circle degrees"
    if n == 12 and c[1:] == (8, 1, 0):
        assert sum(d[1] for d in degrees if d[2]) == 16
        for d, v in zip(degrees, active):
            if d[2]:
                assert d[1] <= 3
            else:
                assert d[1] == 4 and delete(v[:4], v[4:]) == (8, 4, 0, 0)
        return "cube"
    raise AssertionError(("untreated case", n, a, b, rows, counts))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active")
    check_eleven_lines()
    for n in range(4, 13):
        build(n)
        if n < 9:
            continue
        cases = Counter()
        for a, b, rows in search(n):
            print(" residual", a, b, "local rows", len(rows))
            for x in populations(rows, n, target(a, b)):
                if not intersections(a, b, rows, x):
                    continue
                if n == 11 and not pair_balance(n, a, b, rows, x):
                    continue
                cases[finish(n, a, b, rows, x)] += 1
        print(f"Order {n}, populations requiring a geometric argument: {dict(cases)}", flush=True)
        # Building the next table uses the geometric exclusions in README.md.


if __name__ == "__main__":
    main()
