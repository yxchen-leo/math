"""Verify the finite rank lower bounds used for MathOverflow 488270.

Python 3.9+ with the standard library. Run python verify.py.
This program uses only integer arithmetic. The optional --plain mode
uses ordinary lists for elimination and takes considerably longer.
"""
from functools import lru_cache
from math import comb, factorial
import sys

p = 127
k = 20


@lru_cache(None)
def basis(n):
    """Exponent triples of total degree n, in lexicographic order."""
    return [(i, j, n-i-j) for i in range(n+1) for j in range(n-i+1)]


def harmonic(n, start):
    """The normalized coefficients of z^0 and z^1 use successive factorials."""
    t = {}
    for c in range(n+1):
        for a in range(n-c+1):
            b = n-a-c
            if c < 2:
                val = factorial(start + (n+1)*c + a)
            else:
                val = -t[a+2, b, c-2] - t[a, b+2, c-2]
            t[a, b, c] = val % p
    return {(a, b, c): comb(n, a)*comb(n-a, b)*v % p
            for (a, b, c), v in t.items()}


def product(f, g):
    out = {}
    for (a, b, c), u in f.items():
        for (i, j, l), v in g.items():
            m = (a+i, b+j, c+l)
            out[m] = (out.get(m, 0) + u*v) % p
    return out


def derivative(f, j):
    out = {}
    for m, v in f.items():
        if m[j]:
            b = list(m)
            b[j] -= 1
            out[tuple(b)] = m[j]*v % p
    return out


def laplacian(f):
    out = {}
    for j in range(3):
        for m, v in derivative(derivative(f, j), j).items():
            out[m] = (out.get(m, 0) + v) % p
    return out


def packed(columns, rows):
    """Insert columns into a basis with least nonzero positions as pivots."""
    ones = sum(1 << (16*i) for i in range(len(rows)))
    mask = p*ones

    def reduce_lanes(n):
        # Each 16-bit digit is between 0 and 126+126^2 = 16002.
        # Fold at 2^7 = 1 mod 127. Each folded digit is < 254.
        # Bit 7 of (digit+1) detects exactly when to subtract 127.
        z = (n & mask) + ((n >> 7) & mask)
        return z - p*(((z + ones) >> 7) & ones)

    pivots = {}
    minor = 1
    for col in columns:
        buf = bytearray(2*len(rows))
        for t, a in col.items():
            buf[2*rows[t]] = a % p
        v = int.from_bytes(buf, "little")
        while v:
            # Round the index of the first set bit down to a digit boundary.
            s = (((v & -v).bit_length()-1)//16)*16
            a = (v >> s) & p
            if s not in pivots:
                minor = minor*a % p
                pivots[s] = reduce_lanes(v*pow(a, -1, p))
                break
            v = reduce_lanes(v + (p-a)*pivots[s])
    return len(pivots), minor


def plain(columns, rows):
    """Same pivot order using ordinary Gaussian elimination over F_127."""
    pivots = {}
    minor = 1
    for col in columns:
        v = [0]*len(rows)
        for t, a in col.items():
            v[rows[t]] = a % p
        for j in range(len(rows)):
            a = v[j]
            if not a:
                continue
            if j not in pivots:
                minor = minor*a % p
                b = pow(a, -1, p)
                pivots[j] = [(b*u) % p for u in v]
                break
            v = [(x-a*y) % p for x, y in zip(v, pivots[j])]
    return len(pivots), minor


def verify(name, degree, columns, expected, eliminate):
    rows = {m: i for i, m in enumerate(basis(degree))}
    rank, minor = eliminate(columns, rows)
    if rank != expected or not minor:
        raise ArithmeticError((name, rank, expected, minor))
    print(f"{name:>9} {len(rows):4} {rank:4} {minor:4}", flush=True)


def run(eliminate):
    P, Q = harmonic(k, 0), harmonic(k+1, 2*k+1)
    if any(laplacian(P).values()) or any(laplacian(Q).values()):
        raise ArithmeticError("the given polynomials must be harmonic")
    grad = [derivative(P, i) for i in range(3)]
    print("     test rows rank  det")
    verify("Hessian", k-2,
           (derivative(grad[i], j) for i in range(3) for j in range(i, 3)),
           5, eliminate)
    verify("quartics", k+3,
           (product(g, {m: 1}) for g in grad[:2] for m in basis(4)),
           30, eliminate)
    for d in range(2, k+4):
        extra = []
        if d == 3:
            extra = [derivative(Q, i) for i in range(3)]
        if d == 4:
            extra = [Q]
        if d == k+3:
            extra = [product(P, P), laplacian(product(Q, Q))]

        def columns():
            for g in grad:
                for m in basis(d):
                    yield laplacian(product(g, {m: 1}))
            yield from extra

        r = 3*len(basis(d)) - 3*len(basis(d-k+1))
        if d == 2:
            r -= 3
        verify(f"L{d}+{len(extra)}", k+d-3, columns(), r+len(extra), eliminate)
    print("All 24 rank tests passed.")


if __name__ == "__main__":
    run(plain if "--plain" in sys.argv else packed)
