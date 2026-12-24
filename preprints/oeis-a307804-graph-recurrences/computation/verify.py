"""Exact finite checks for A307804. Standard-library Python 3, no network."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb

# OEIS A307804, rows 0 through 6, https://oeis.org/A307804
REFERENCE = [
    [1], [0, 1], [0, 2, 1], [0, 14, 6, 1], [0, 201, 68, 12, 1],
    [0, 4704, 1285, 200, 20, 1], [0, 160890, 36214, 4815, 460, 30, 1],
]


def enumerate_matrices(n):
    """Each row is an unordered pair of heads, with repetition allowed."""
    counts = [0] * (n + 1)
    capacity = [2] * n
    heads = list(combinations_with_replacement(range(n), 2))

    def visit(i, groups):
        if i == n:
            # All column capacities are zero since we used exactly 2*n arcs.
            counts[len(set(groups))] += 1
            return
        for u, v in heads:
            if capacity[u] == 0 or capacity[v] <= (u == v):
                continue
            capacity[u] -= 1
            capacity[v] -= 1
            old_u, old_v = groups[u], groups[v]
            visit(i + 1, tuple(groups[i] if z == old_u or z == old_v else z
                               for z in groups))
            capacity[u] += 1
            capacity[v] += 1

    visit(0, tuple(range(n)))
    return counts


def check(b):
    """Test the two identities using d obtained from the triangular relation."""
    N = len(b) - 1
    assert b[1] == 1
    T = [[Q(0)] * (N + 1) for _ in range(N + 1)]
    T[0][0] = Q(1)
    c, d = [Q(0)] * N, [Q(0)] * N
    for n in range(N):
        for k in range(n + 1):
            T[n + 1][k + 1] = sum(comb(n, i) * b[i + 1] * T[n - i][k]
                                   for i in range(n + 1))
        assert T[n + 1][n + 1] == 1
        c[n] = n * b[n + 1] - sum(comb(n + 1, j + 1) * b[n - j + 1] * c[j]
                                   for j in range(1, n))
        d[n] = b[n + 1] - sum(T[n][j] * d[j] for j in range(n))
        for k in range(n + 1):
            assert T[n + 1][k + 1] == sum(comb(j, k) * d[j - k] * T[n][j]
                                          for j in range(k, n + 1))
        m = n + 1
        for k in range(1, m):
            assert (m - k) * T[m][k] == sum(
                c[j - 1] * comb(m, j) * T[m - j + 1][k] for j in range(2, m - k + 2)
            )
    return [row[:i + 1] for i, row in enumerate(T)], c, d


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    rows = [enumerate_matrices(n) for n in range(len(REFERENCE))]
    assert rows == REFERENCE
    table, c, d = check([0] + [r[1] for r in rows[1:]])
    assert rows == table
    for n, row in enumerate(rows):
        print(n, row)
    print("c[0:6] =", list(map(str, c)))
    print("d[0:6] =", list(map(str, d)))
    for weights in ([1] * 29, [0, 1] + [0] * 27,
                    [9, 1] + [Q((-1)**i * (i % 5), i + 1) for i in range(2, 29)]):
        check(weights)
    print("OK: actual matrices through n=6 and three rational weight tests through n=28.")
