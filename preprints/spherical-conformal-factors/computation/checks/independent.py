"""Independent verification for the fixed 20-jet, with NumPy integer arrays.

The recurrence, polynomial dictionaries and pivot procedure of record/verify.py
are deliberately unused. Index x,y in dense arrays and infer the z exponent
by homogeneity. The default field has 1009 elements.
"""
from math import comb, factorial, isqrt
from pathlib import Path
from argparse import ArgumentParser
import json
import numpy as np


def dense(n, off, p):
    out = np.zeros((n+1, n+1), dtype=np.int64)
    for x in range(n+1):
        for y in range(n-x+1):
            u, r = divmod(n-x-y, 2)
            # Expand (-partial_x^2 - partial_y^2)^u on the data for z^r.
            vals = sum(comb(u, i)*factorial(off + (n+1)*r + x+2*i)
                       for i in range(u+1))
            coeff = factorial(n)//(factorial(x)*factorial(y)*factorial(n-x-y))
            out[x, y] = ((-1)**u*vals*coeff) % p
    return out


def axes(n):
    # Diagonals in x+y, including (0,0,n) first.
    return np.array([(x, s-x, n-s) for s in range(n+1) for x in range(s+1)],
                    dtype=np.int64)


def derivative(A, j, p):
    n = len(A)-1
    indices = axes(n-1)
    shifted = indices.copy()
    shifted[:, j] += 1
    out = np.zeros((n, n), dtype=np.int64)
    out[indices[:, 0], indices[:, 1]] = (
        A[shifted[:, 0], shifted[:, 1]]*shifted[:, j]) % p
    return out


def lap(A, p):
    return sum(derivative(derivative(A, j, p), j, p) for j in range(3)) % p


def square(A, p):
    n = len(A)
    out = np.zeros((2*n-1, 2*n-1), dtype=np.int64)
    for x, y in zip(*np.nonzero(A)):
        out[x:x+n, y:y+n] += A[x, y]*A
    return out % p


def vector(A):
    x, y, _ = axes(len(A)-1).T
    return A[x, y]


def shifted(A, d, apply_laplacian, p):
    """Columns for A times the monomials of degree d, z-high first."""
    n = len(A)-1+d
    out = []
    for x, y, _ in axes(d):
        b = np.zeros((n+1, n+1), dtype=np.int64)
        b[x:x+len(A), y:y+len(A)] = A
        out.append(vector(lap(b, p) if apply_laplacian else b))
    return out


def rank(columns, p):
    # Row elimination in horizontally concatenated column matrices.
    a = np.column_stack(columns).astype(np.int64, order="C")
    nr, nc = a.shape
    k = 0
    for j in range(nc):
        r = a[k:, j].nonzero()[0]
        if not r.size:
            continue
        u = k+int(r[-1])
        a[[u, k]] = a[[k, u]]
        row = a[k, j:]
        row[:] = (row * pow(int(row[0]), -1, p)) % p
        tail = a[k+1:, j:]
        # All entries are reduced first. Every product has absolute value < p^2.
        tail[:] = (tail - tail[:, 0, None]*row) % p
        k += 1
        if k == nr:
            break
    return k


def compute(p):
    if not (83 < p < 100000 and all(p % d for d in range(2, isqrt(p)+1))):
        raise ValueError("Expected a prime from 89 to 99991")
    P = dense(20, 0, p)
    Q = dense(21, 41, p)
    if np.any(lap(P, p)) or np.any(lap(Q, p)):
        raise ArithmeticError("not harmonic")
    G = [derivative(P, i, p) for i in range(3)]
    rows = []

    def check(test, cols, want):
        got = rank(cols, p)
        if got != want:
            raise ArithmeticError((test, got, want))
        rows.append(dict(name=test, rows=len(cols[0]), columns=len(cols), rank=got))
        print(test, got, flush=True)

    check("Hessian", [vector(derivative(G[i], j, p))
                      for i in range(3) for j in range(i+1)], 5)
    check("quartics", shifted(G[1], 4, False, p) + shifted(G[0], 4, False, p), 30)
    for d in range(2, 24):
        cols = sum([shifted(g, d, True, p) for g in reversed(G)], [])
        extra = []
        if d == 3:
            extra = [vector(derivative(Q, j, p)) for j in (2, 1, 0)]
        if d == 4:
            extra = [vector(Q)]
        if d == 23:
            extra = [vector(lap(square(Q, p), p)), vector(square(P, p))]
        base = 3*comb(d+2, 2) - (3*comb(d-17, 2) if d >= 19 else 0)
        if d == 2:
            base -= 3
        check("degree " + str(d), extra+cols, base+len(extra))
    check("Jacobian degree 55", sum([shifted(g, 36, False, p)
                                     for g in reversed(G)], []), comb(57, 2))
    return {"prime": p, "tests": rows}


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--prime", default=1009, type=int)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    data = compute(args.prime)
    if args.save:
        out = Path(__file__).with_name(f"rank-{args.prime}.json")
        out.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
