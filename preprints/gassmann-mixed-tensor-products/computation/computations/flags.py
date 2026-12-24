"""Recompute the diagonal restrictions and commutators in the 6 by 6 example.
Standard-library Python, entries in F_7. Indices in the program start at 0.
The proof of equality of class intersections is by flags, in the paper.
"""
from itertools import product
from math import prod
import json

q = 7
units = range(1, q)
one = tuple(tuple(int(i == j) for j in range(6)) for i in range(6))
mu = lambda r: {a for a in units if pow(a, r, q) == 1}


def ratio(a, b):
    return a*pow(b, -1, q) % q


def key(d):
    a, b, c, z = d
    return ratio(a, b), ratio(b, c), prod(d) % q


def valid(d, r):
    a, b, det = key(d)
    return det in mu(r) and ((r == 2 and a in mu(2) and b == 1)
                             or (r == 3 and b in mu(3) and a == 1))


def orbit(d):
    return {key((c*d[0] % q, c*d[1] % q, c*d[2] % q, c**3*d[3] % q))
            for c in units}


data = list(product(units, repeat=4))
assert all(orbit(d) == {key(d)} for d in data)
assert len(set(map(key, data))) == 6**3
assert all(len([d for d in data if key(d) == k]) == 6 for k in set(map(key, data)))
rows = {}
for r in (2, 3):
    D = {key(d) for d in data if key(d)[-1] in mu(r)}
    B = {key(d) for d in data if valid(d, r)}
    assert {z[2] for z in B} == mu(r)
    assert len(D) % len(B) == 0
    rows[r] = dict(ambient_character_group_size=len(D), allowed_size=len(B),
                   fiber=len(D)//len(B))
assert {key(d) for d in data if valid(d, 2) and valid(d, 3)} == {(1, 1, 1)}


def diag(d):
    t = (*d, 1, 1)
    return tuple(tuple((t[i] if i == j else 0) for j in range(6)) for i in range(6))


def el(i, j, a=1):
    assert i != j
    return tuple(tuple((one[u][v]+a*int((u, v) == (i, j))) % q for v in range(6))
                 for u in range(6))


def mm(*matrices):
    Z = one
    for A in matrices:
        Z = tuple(tuple(sum(a*b for a, b in zip(u, v)) % q for v in zip(*A)) for u in Z)
    return Z


def inverse(A):
    M = [list(a+b) for a, b in zip(A, one)]
    for j in range(6):
        i = next(i for i in range(j, 6) if M[i][j])
        M[j], M[i] = M[i], M[j]
        a = pow(M[j][j], -1, q)
        M[j] = [a*b % q for b in M[j]]
        for i in range(6):
            if i == j:
                continue
            c = M[i][j]
            M[i] = [(u-c*v) % q for u, v in zip(M[i], M[j])]
    Z = tuple(tuple(u[6:]) for u in M)
    assert mm(A, Z) == mm(Z, A) == one
    return Z


def comm(U, V):
    return mm(U, V, inverse(U), inverse(V))


# Each off-block or last-block elementary position admits all six parameters.
roots = {(i, j) for i, j in product(range(6), repeat=2) if i < j or (3 <= j < i)}
special = {(0, 1), (1, 2)}
obtain = {}
for i, j in sorted(roots):
    if (i, j) in special:
        r, slope = ((2, 6) if i == 0 else (3, 2))
        d = next(d for d in data if valid(d, r) and key(d)[i] == slope)
        E = diag(d)
        got = {comm(E, el(i, j, a)) if i == 0 else comm(el(i, j, a), E) for a in units}
    else:
        k = next(k for k in range(6) if (i, k) in roots and (k, j) in roots)
        got = {comm(el(i, k, a), el(k, j)) for a in units}
    assert got == {el(i, j, a) for a in units}
    obtain[(i, j)] = len(got)
assert all(key(d)[1] == 1 for d in data if valid(d, 2))
assert all(key(d)[0] == 1 for d in data if valid(d, 3))
flag_count = prod((q**j-1)//(q-1) for j in (6, 5, 4))
print(json.dumps({
    "field_order": q, "block_determinant_tuples": len(data),
    "quotient_by_scalars": len(set(map(key, data))),
    "input_parameters": rows, "flags": flag_count,
    "degrees": [flag_count*rows[r]['fiber'] for r in (2,3)]+[flag_count*6**3],
    "upper_elementary_positions": len(roots), "cross_commutator_checks": sum(obtain.values()),
    "missing_in_first_internal_commutators": [[2, 3]],
    "missing_in_second_internal_commutators": [[1, 2]]
}, indent=2))
