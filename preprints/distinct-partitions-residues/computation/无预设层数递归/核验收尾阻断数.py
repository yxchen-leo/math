"""Exact divisor-blocking certificates for finishing an antichain recursion.

Run without arguments to verify the reported bounds. With --hosts H ..., also
recover a representation of 27130 compatible with the given larger hosts.
"""
import argparse
from itertools import combinations
from math import lcm


def strict_values(limit):
    n = 100
    q = [1] + [0] * n
    for part in range(1, n + 1):
        for j in range(n, part - 1, -1):
            q[j] += q[j - part]
    assert q[-1] > limit
    # q is nondecreasing by adding one to the largest part.
    return sorted({x for x in q[1:] if x <= limit}, reverse=True)


def witness(r, values, forbidden, max_terms):
    def search(rem, pool, count):
        if rem in pool:
            return (rem,)
        if count < 2:
            return None
        pool = [x for x in pool if x < rem]
        if sum(pool[:count]) < rem:
            return None
        for j, a in enumerate(pool):
            if a * count < rem:
                break
            next_pool = [b for b in pool[j + 1:] if a % b]
            tail = search(rem - a, next_pool, count - 1)
            if tail:
                return (a,) + tail
        return None

    available = [x for x in values if all(h % x for h in forbidden)]
    for depth in range(1, min(max_terms, len(available)) + 1):
        row = search(r, available, depth)
        if row:
            return row
    return None


def verify_bound(r, bound, max_terms, check_sharp=False):
    values = strict_values(r)
    visited = set()

    def prove(d):
        if d >= bound or d in visited:
            return
        visited.add(d)
        row = witness(r, values, [d], max_terms)
        assert row is not None
        assert sum(row) == r and all(a in values and d % a for a in row)
        assert all(a > b and a % b for a, b in combinations(row, 2))
        # Any blocking h divisible by d must be divisible by one of these lcms.
        for a in row:
            prove(lcm(d, a))

    prove(1)
    if check_sharp:
        assert witness(r, values, [bound], max_terms) is None
    return len(visited)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hosts', type=int, nargs='+')
    args = parser.parse_args()
    cutoff_values = strict_values(164)
    modulus = 1
    for a in cutoff_values:
        while a % 3 == 0:
            a //= 3
        modulus = lcm(modulus, a)
    assert modulus == 7708069878080
    multiples = [a for a in cutoff_values if a % 3 == 0]
    assert multiples == [54, 27, 18, 15, 12, 6, 3]
    best = max(sum(row) for k in range(len(multiples) + 1)
               for row in combinations(multiples, k)
               if all(a % b for a, b in combinations(row, 2)))
    assert best == 81
    print('M_164:', modulus, 'largest admissible small tail:', best)
    print('668 (unrestricted):', verify_bound(668, 206331840, 100, True), 'divisor states')
    print('27130 (at most 5 terms):', verify_bound(27130, 74821386015363778560, 5, True), 'divisor states')
    for r in range(27126, 27131):
        verify_bound(r, 10**12, 5)
    print('Every r in [27126,27130] tolerates each joint lcm < 10^12.')
    if args.hosts:
        if min(args.hosts) <= 27130:
            parser.error('all previous terms must exceed 27130')
        if any(max(a, b) % min(a, b) == 0 for a, b in combinations(args.hosts, 2)):
            parser.error('the previous terms already have a divisibility conflict')
        print('Terminal values:', witness(27130, strict_values(27130), args.hosts, 5))
