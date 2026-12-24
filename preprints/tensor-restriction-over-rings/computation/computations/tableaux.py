"""Integral tests of the tableau constructions in Part V. Uses only Python 3.10+.

Source: construct row and alternating column maps, multiply their entries
as integers, and test the unit triangularity. Target: compute the entire
transition matrix to standard bideterminants and invert it over Z.
"""
from functools import cache
from itertools import combinations, permutations, product, combinations_with_replacement
from math import comb, factorial, gcd, prod
from pathlib import Path
import argparse


def partitions(n, height, bound=None):
    if n == 0:
        yield ()
    elif height:
        for j in range(min(bound or n, n), 0, -1):
            for rest in partitions(n-j, height-1, j):
                yield (j,) + rest


def heights(shape):
    return tuple(sum(i < a for a in shape) for i in range(shape[0]))


def standards(shape):
    # Lexicographically increasing row words.
    def extend(w, used):
        if used == shape:
            yield w
        for i, size in enumerate(shape):
            if used[i] < size and (i == 0 or used[i] < used[i-1]):
                yield from extend(w+(i,), used[:i]+(used[i]+1,)+used[i+1:])
    yield from extend((), (0,)*len(shape))


def hook_count(shape):
    den = prod(shape[i]-j+h-i-1 for j, h in enumerate(heights(shape)) for i in range(h))
    q, rem = divmod(factorial(sum(shape)), den)
    assert not rem
    return q


def columns(word, hs):
    ans = [[] for _ in hs]
    used = [0]*max(hs)
    for t, i in enumerate(word):
        ans[used[i]].append(t)
        used[i] += 1
    return tuple(tuple(c) for c in ans)


def sign(v):
    return (-1)**sum(a > b for i, b in enumerate(v) for a in v[:i])


@cache
def signed(h):
    return tuple((p, sign(p)) for p in permutations(range(h)))


# A full-spark Vandermonde test matrix. The row order is deliberately unusual.
MAT = ((1, 2, 4, 8), (1, 3, 9, 27), (1, 5, 25, 125))
F = (2, 0, 1)


def det(A, rows, cols):
    return sum(e*prod(A[r][cols[p[i]]] for i, r in enumerate(rows))
               for p, e in signed(len(rows)))


def alternating_words(tcols, index, n):
    for term in product(*(signed(len(c)) for c in tcols)):
        w = [None]*n
        for c, ind, (p, e) in zip(tcols, index, term):
            for i, k in enumerate(c):
                w[k] = ind[p[i]]
        yield tuple(w), prod(e for p, e in term)


def check_source(max_n=8):
    total = shapes = nonzero = explicit = 0
    for n in range(1, max_n+1):
        for mu in partitions(n, 3):
            shapes += 1
            hs = heights(mu)
            ws = list(standards(mu))
            assert len(ws) == hook_count(mu) and ws == sorted(ws)
            choices = [list(combinations(range(4), h)) for h in hs]
            ind = [c[(i+n) % len(c)] for i, c in enumerate(choices)]
            a = prod(det(MAT, F[:h], c) for h, c in zip(hs, ind))
            assert a != 0
            for j, t in enumerate(ws):
                cols = columns(t, hs)
                assert tuple(map(len, cols)) == hs
                V = list(alternating_words(cols, ind, n)) if n <= 6 else []
                for i, s in enumerate(ws):
                    total += 1
                    rowsets = [tuple(s[pos] for pos in C) for C in cols]
                    if any(len(set(v)) != len(v) for v in rowsets):
                        q = 0
                    else:
                        assert i >= j
                        assert all(sorted(v) == list(range(h)) for v, h in zip(rowsets, hs))
                        q = prod(map(sign, rowsets))
                    assert i != j or q == 1
                    nonzero += (q != 0)
                    if V:
                        # Independently evaluate the entries of U A^(tensor n) V.
                        entry = sum(e*prod(MAT[F[r]][c] for r, c in zip(s, w)) for w, e in V)
                        assert entry == q*a
                        explicit += 1
    return f"source shapes={shapes} tableau pairs={total} nonzero={nonzero} explicit={explicit}"


def ssyt(mu, size):
    pool = [combinations(range(size), h) for h in heights(mu)]
    for t in product(*pool):
        if all(a <= b for left, right in zip(t, t[1:]) for a, b in zip(left, right)):
            yield t


def basis_polynomial(s, t, r):
    # Monomials are sorted tuples of variable indices.
    out = {(): 1}
    for row, col in zip(s, t):
        z = {}
        for p, e in signed(len(row)):
            v = tuple(r*a + col[p[i]] for i, a in enumerate(row))
            for u, c in out.items():
                w = tuple(sorted(u+v))
                z[w] = z.get(w, 0) + c*e
        out = {k: c for k, c in z.items() if c}
    return out


def add_multiple(target, source, c):
    for i, x in source.items():
        target[i] = target.get(i, 0) + c*x
        if not target[i]:
            del target[i]


def inverse(rows):
    # Unimodular integer elimination using Euclidean division.
    n = len(rows)
    a = [dict(row) for row in rows]
    b = [{i: 1} for i in range(n)]
    for j in range(n):
        while True:
            _, k = min((abs(a[i][j]), i) for i in range(j, n) if j in a[i])
            for matrix in (a, b):
                matrix[j], matrix[k] = matrix[k], matrix[j]
            if a[j][j] < 0:
                for matrix in (a, b):
                    matrix[j] = {k: -c for k, c in matrix[j].items()}
            p = a[j][j]
            for i in range(j+1, n):
                if j in a[i]:
                    factor = -(a[i][j] // p)
                    add_multiple(a[i], a[j], factor)
                    add_multiple(b[i], b[j], factor)
            if p == 1:
                break
            assert any(j in a[i] for i in range(j+1, n)), "nonunit pivot divisor"
        for i in range(j):
            if j in a[i]:
                factor = -a[i][j]
                add_multiple(a[i], a[j], factor)
                add_multiple(b[i], b[j], factor)
    for i, z in enumerate(b):
        assert a[i] == {i: 1}
        total = {}
        for j, c in z.items():
            add_multiple(total, rows[j], c)
        assert total == {i: 1}
    return b


def rank(rows):
    pivots = {}
    for row in rows:
        v = dict(row)
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            a, b = v[i], u[i]
            d = gcd(a, b)
            v = {j: c*(b//d) for j, c in v.items()}
            add_multiple(v, u, -(a//d))
    return len(pivots)

def check_target(m, r, n):
    mono = {p: i for i, p in enumerate(combinations_with_replacement(range(m*r), n))}
    shapes, rows = [], []
    for mu in partitions(n, min(m, r)):
        for s in ssyt(mu, m):
            for t in ssyt(mu, r):
                rows.append({mono[k]: c for k, c in basis_polynomial(s, t, r).items()})
                shapes.append(mu)
    assert len(mono) == len(rows) == comb(m*r + n - 1, n)
    inv = inverse(rows)
    dp = [[{} for _ in range(m**n)] for __ in rows]
    for i, u in enumerate(product(range(m), repeat=n)):
        for j, v in enumerate(product(range(r), repeat=n)):
            a = mono[tuple(sorted(x*r+y for x, y in zip(u, v)))]
            for z, c in inv[a].items():
                dp[z][i][j] = c
    ranks = {}
    for mu, matrix in zip(shapes, dp):
        t = rank(matrix)
        assert t > 0
        ranks[mu] = max(ranks.get(mu, 0), t)
    return f"target {m}x{r} n={n} basis={len(rows)} max ranks by shape={ranks}"


def run():
    lines = [check_source()]
    for m, r, max_n in [(2, 2, 6), (2, 3, 5), (3, 3, 4)]:
        for n in range(1, max_n+1):
            lines.append(check_target(m, r, n))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: the checks use assert.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate the reference output")
    a = parser.parse_args()
    out = run()
    print(out, end="")
    data = Path(__file__).with_name("tableaux.txt")
    if a.write:
        data.write_bytes(out.encode("ascii"))
    assert out == data.read_text(encoding="ascii")
