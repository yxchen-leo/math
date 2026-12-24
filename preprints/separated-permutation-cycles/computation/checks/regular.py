"""Count permutations whose cycles avoid pairs at distance < d.

Uses only Python 3.10+ standard library.  No table or downloaded data needed.
A separate verification program compares several mathematically different methods.
"""
from collections import Counter
from functools import lru_cache
from math import comb, factorial


def advance(states, d, weight=1):
    """Insert the next largest letter. A new cycle has formal weight 'weight'."""
    nxt = Counter()
    for (available, recent), count in states.items():
        # s = 0 denotes starting a new cycle, otherwise insert after one of s letters.
        for s, multiplicity in Counter((0,) + available).items():
            pool = list(available)
            if s:
                pool.remove(s)
            tail = recent + (s + 1,)
            if len(tail) == d:
                pool.append(tail[0])
                tail = tail[1:]
            nxt[tuple(sorted(pool)), tail] += count * (s or weight) * multiplicity
    return nxt


def counts(n, d, weight=1):
    """Return all sums of weight**(#cycles) for sizes 0..n, and fixed d >= 1."""
    if d < 1 or n < 0:
        raise ValueError("n >= 0 and d >= 1 required")
    ans = [1]
    if d == 1:
        for i in range(n):
            ans.append(ans[-1] * (i + weight))
        return ans
    states = {((), ()): 1}
    for _ in range(n):
        states = advance(states, d, weight)
        ans.append(sum(states.values()))
    return ans


def by_cycles(n, d):
    """Coefficient list indexed by number of cycles, for a single n."""
    if d < 1 or n < 0:
        raise ValueError("n >= 0 and d >= 1 required")
    states = {((), ()): 1}
    for _ in range(n):
        states = advance(states, d)
    ans = [0] * (n + 1)
    for (pool, tail), v in states.items():
        ans[len(pool) + len(tail)] += v
    return ans


def bell_list(n):
    b = [1]
    for k in range(n):
        b.append(sum(comb(k, i) * x for i, x in enumerate(b)))
    return b


def product(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def new_polys(r):
    """For every S subset of 1..r compute P(all positions j+1, j in S, repeat).

    Variable is 1/q for q iid uniform colors. Compute 'all new' by scanning
    backwards, then apply inclusion-exclusion via an in-place subset sum.
    """
    p = []
    for mask in range(1 << r):
        a = [1]
        for i in range(r):
            a = product(a, [1, -(mask >> i).bit_count()])
        p.append(a if mask.bit_count() % 2 == 0 else [-x for x in a])
    for j in range(r):
        bit = 1 << j
        for mask in range(1 << r):
            if mask & bit:
                p[mask] = [x + y for x, y in zip(p[mask], p[mask ^ bit])]
    return p


@lru_cache(None)
def strip_coefficients(r):
    """Coefficients c_j with A(2d+r,d)=sum_j c_j B_(d+r+1-j) for 0<=r<=d."""
    if r < 0:
        raise ValueError("r >= 0 required")
    polys = new_polys(r)
    c = [0] * (2 * r + 1)
    for mask, p in enumerate(polys):
        rev = sum(((mask >> i) & 1) << (r - 1 - i) for i in range(r))
        for j, z in enumerate(product(p, polys[rev])):
            c[j] += z
    return tuple(c)


def strip(n, d):
    if d < 1 or not 0 <= n <= 3 * d:
        raise ValueError("0 <= n <= 3d and d >= 1 required")
    if n <= d:
        return 1
    m = n - d + 1
    b = bell_list(m)
    return sum(x * b[m - j] for j, x in enumerate(strip_coefficients(max(n - 2*d, 0))))


def by_subsets(n, d, weight=1, cyclic=False):
    """Independent labeled-set recurrence. Remove the ENTIRE cycle of the minimum."""
    if d < 1 or n < 0:
        raise ValueError("n >= 0 and d >= 1 required")

    def compatible(i, j):
        dist = abs(i - j)
        return dist >= d and (not cyclic or n - dist >= d)

    can = [sum(1 << j for j in range(n) if compatible(i, j)) for i in range(n)]

    @lru_cache(None)
    def count(remaining):
        if not remaining:
            return 1
        bit = remaining & -remaining

        def visit(block, pool):
            ways = factorial(block.bit_count() - 1) * count(remaining ^ block)
            while pool:
                nxt = pool & -pool
                pool ^= nxt
                ways += visit(block | nxt, pool & can[nxt.bit_length() - 1])
            return ways

        return weight * visit(bit, remaining & can[bit.bit_length() - 1])

    return count((1 << n) - 1)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("d", type=int)
    parser.add_argument("--method", default="auto", choices=["auto", "insert", "strip", "subsets", "cycles", "cyclic"])
    args = parser.parse_args()
    n, d, method = args.n, args.d, args.method
    if method == "auto":
        method = "strip" if n <= 3*d and n - 2*d <= 14 else "insert"
    if method == "insert":
        print(counts(n, d)[-1])
    elif method == "strip":
        print(strip(n, d))
    elif method == "cycles":
        print(by_cycles(n, d))
    else:
        print(by_subsets(n, d, cyclic=method == "cyclic"))
