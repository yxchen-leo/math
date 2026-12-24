"""Check the two repaired unit exchanges and the finite part of the obstruction at 2.
Uses only integer arithmetic and dynamic programming for partitions into distinct parts.
Run with Python 3; no external data or libraries are required.
"""
from itertools import combinations
from math import isqrt


def partition_table(bound):
    values = [1] + [0] * bound
    for part in range(1, bound + 1):
        for n in range(bound, part - 1, -1):
            values[n] += values[n - part]
    return values


def pentagonal_terms(bound):
    result = [(0, 1)]
    for k in range(1, isqrt(bound) + 2):
        for g in (k * (3*k - 1) // 2, k * (3*k + 1) // 2):
            if g <= bound:
                result.append((g, (-1)**k))
    return sorted(result)


def euler_row(n):
    return {n - g: sign for g, sign in pentagonal_terms(n)}


def signed_sum(row, q):
    return sum(sign * q[i] for i, sign in row.items())


def bad_pairs(row, q):
    return [(i, j) for i, j in combinations(sorted(row), 2)
            if row[i] == row[j] and q[j] % q[i] == 0]


def repair_and_check(q, n, m, t, expected):
    first = euler_row(n)
    assert set(first.values()) <= {-1, 1} and abs(signed_sum(first, q)) == 1
    conflicts = bad_pairs(first, q)
    assert conflicts and all(m in pair for pair in conflicts)
    at = m + t * (3*t - 1) // 2
    zero = euler_row(at)
    assert at % 2 and min(zero) == m and signed_sum(zero, q) == 0
    sign = first[m] * zero[m]
    active = dict(first)
    for i, coeff in zero.items():
        active[i] = active.get(i, 0) - sign * coeff
    active = {i: coeff for i, coeff in active.items() if coeff}
    assert signed_sum(active, q) == signed_sum(first, q)
    assert set(active.values()) == {-1, 1}
    assert len({q[i] for i in active}) == len(active)
    assert not bad_pairs(active, q)
    result = len(conflicts), len(active), min(active)
    assert result == expected
    if n == 5764:
        p = 119677
        assert p % 8 == 5 and all(p % d for d in range(2, isqrt(p) + 1))
        assert [i for i in active if q[i] % 2] == [2882]
        assert q[2882] == p * 7813205950755193676462972392161469
    print(f"Euler row {n}, cancel q({m}) using row {at}: "
          f"{result[0]} original conflicts, {result[1]} final terms, "
          f"smallest final index {result[2]}, final difference {signed_sum(active,q)}")


def check_small_odds(q):
    odd = [(n, x) for n, x in enumerate(q[:4001]) if x > 1 and x % 2]
    assert len(odd) == 100 and odd[-1][0] == 3927
    previous = 0
    gaps = []
    for n, value in odd:
        gaps.append(value - previous)
        previous += value
    assert min(gaps) == 2
    print("Odd strict-partition values greater than 1 through n=4000: "
          "100 values; smallest value minus its predecessors' sum = 2.")


if __name__ == "__main__":
    q = partition_table(9200)
    repair_and_check(q, 5764, 29, 68, (19, 258, 152))
    repair_and_check(q, 8694, 68, 78, (1, 306, 219))
    check_small_odds(q)
