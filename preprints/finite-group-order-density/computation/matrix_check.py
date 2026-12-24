"""Order distribution of PSL(3,4) extended by two different involutions.

Run with Python 3.10 or later. Only the standard library is used.
Matrices are row-major tuples. GF(4) elements 0, 1, a, a+1 use the
binary expansion of their coefficients and a^2 = a + 1.
"""
from collections import Counter
from itertools import product
import json

M = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
BAR = (0, 1, 3, 2)
I = (1, 0, 0, 0, 1, 0, 0, 0, 1)


def prod(A, B):
    return tuple(M[A[r]][B[c]] ^ M[A[r+1]][B[c+3]] ^ M[A[r+2]][B[c+6]]
                 for r in (0, 3, 6) for c in (0, 1, 2))


def cof(A):
    """The cofactor matrix, equal to the inverse transpose on SL(3,4)."""
    a, b, c, d, e, f, g, h, i = A
    return (M[e][i] ^ M[f][h], M[d][i] ^ M[f][g], M[d][h] ^ M[e][g],
            M[b][i] ^ M[c][h], M[a][i] ^ M[c][g], M[a][h] ^ M[b][g],
            M[b][f] ^ M[c][e], M[a][f] ^ M[c][d], M[a][e] ^ M[b][d])


def unitary(A):
    return tuple(BAR[x] for x in cof(A))


def elements():
    for A in product(range(4), repeat=9):
        if next((x for x in A[:3] if x), 0) != 1:
            continue
        C = cof(A)
        det = M[A[0]][C[0]] ^ M[A[1]][C[1]] ^ M[A[2]][C[2]]
        if det == 1:
            yield A


def projective_order(A):
    B = A
    for k in range(1, 20161):
        if B[0] and all(b == M[B[0]][v] for b, v in zip(B, I)):
            return k
        B = prod(B, A)
    raise ValueError('no scalar power')


def verify(theta=unitary):
    inner, outer = Counter(), Counter()
    for A in elements():
        U = theta(A)
        assert theta(U) == A
        assert prod(A, tuple(cof(A)[i] for i in (0, 3, 6, 1, 4, 7, 2, 5, 8))) == I
        inner[projective_order(A)] += 1
        outer[2 * projective_order(prod(A, U))] += 1
    total = inner + outer
    assert sum(inner.values()) == sum(outer.values()) == 20160
    target = set(range(1, 9))
    if theta is cof:
        target.add(10)
    assert set(total) == target
    return dict(subgroup=dict(sorted(inner.items())),
                coset=dict(sorted(outer.items())), full=dict(sorted(total.items())))


def both():
    return dict(unitary=verify(), graph=verify(cof))


if __name__ == '__main__':
    print(json.dumps(both(), indent=2))
