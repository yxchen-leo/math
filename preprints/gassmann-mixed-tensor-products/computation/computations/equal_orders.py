"""The equal-order counterexample in PSL_6(7). Exact standard-library checks.

P is the degree-six permutation representation of PSL_2(5).
W is the exterior square of the augmentation representation on five letters.
Everything after constructing the permutation group uses F_7.
"""
from itertools import product, combinations
from random import Random
import json

q = 7
I6 = tuple(range(6))
y = (1, 2, 0, 5, 3, 4)
g = (0, 3, 4, 2, 5, 1)


def lin(a, b, c, d):
    def div(u, v):
        return (u * pow(v, -1, 5)) % 5 if v % 5 else 5
    return tuple(div(a*i+b, c*i+d) for i in range(5)) + (div(a, c),)


K = sorted({lin(a,b,c,d) for a,b,c,d in product(range(5), repeat=4) if (a*d-b*c) % 5 == 1})
assert len(K) == 60 and y == lin(1,3,4,3) and g == lin(1,0,1,1)


def compose(a, b):
    return tuple(a[i] for i in b)


def invperm(a):
    return tuple(a.index(i) for i in range(len(a)))


def order(a):
    b = a
    for m in range(1, 61):
        if b == I6:
            return m
        b = compose(b, a)
    raise AssertionError("invalid permutation order")


# Conjugation on the five centralizers of involutions gives the five-letter action.
invcls = sorted({tuple(k for k in K if compose(k,h) == compose(h,k))
                 for h in K if order(h) == 2})
assert len(invcls) == 5 and all(len(z) == 4 for z in invcls)


def five(h):
    r = invperm(h)
    return tuple(invcls.index(tuple(sorted(compose(compose(h,k),r) for k in z)))
                 for z in invcls)


assert len({five(h) for h in K}) == 60
assert all(compose(a,b) in K for a,b in product(K,repeat=2))
assert len({(a[1],a[2]) for a in K}) == 30


def mat(f, n=6):
    return tuple(tuple(f(i,j) % q for j in range(n)) for i in range(n))


I = mat(lambda i,j: i == j)


def scale(a, M):
    return mat(lambda i,j: a*M[i][j])


def mm(*args):
    A = args[0]
    for B in args[1:]:
        bt = tuple(zip(*B))
        A = mat(lambda i,j: sum(a*b for a,b in zip(A[i],bt[j])))
    return A


def gauss(A):
    M = [list(a + b) for a,b in zip(A,I)]
    det = 1
    for j in range(6):
        k = next((k for k in range(j,6) if M[k][j]), None)
        if k is None:
            return 0, None
        if k != j:
            det = -det
            M[k], M[j] = M[j], M[k]
        v = M[j][j]
        det = det*v % q
        M[j] = [pow(v,-1,q)*b % q for b in M[j]]
        for k in range(6):
            if k == j:
                continue
            c = M[k][j]
            M[k] = [(b-c*a) % q for b,a in zip(M[k],M[j])]
    return det, tuple(tuple(row[6:]) for row in M)


def inv(A):
    d, B = gauss(A)
    assert d and mm(A,B) == I
    return B


def trans(a,b,c):
    return mat(lambda i,j: int(i==j)+c*int((i,j)==(a,b)))


def wedge(h):
    v = five(h)
    # Standard basis b_i=e_i-e_4 on the augmentation module.
    U = mat(lambda i,j: int(i==v[j])-int(i==v[4]),4)
    pairs = list(combinations(range(4),2))
    def minor(i,j):
        a,b = pairs[i]
        c,d = pairs[j]
        return U[a][c]*U[b][d]-U[b][c]*U[a][d]
    return mat(minor)


def tr(A):
    return sum(A[i][i] for i in range(6)) % q


def normalized(A):
    val = next(x for row in A for x in row if x)
    return scale(pow(val,-1,q),A)


P = {h: mat(lambda i,j: i == h[j]) for h in K}
W = {h: wedge(h) for h in K}
for rep in (P,W):
    assert len({normalized(M) for M in rep.values()}) == 60
    assert all(gauss(M)[0] == 1 for M in rep.values())
    for a,b in product(K,repeat=2):
        assert mm(rep[a],rep[b]) == rep[compose(a,b)]

rng = Random(275369)
def conjugator(h):
    # Project to intertwiners by cyclic averaging. A candidate is accepted
    # only after exact equality and its determinant have been checked.
    m = order(h)
    A = inv(P[h])
    B = scale(-1 if m == 2 else 1, W[h])
    for _ in range(500):
        X = mat(lambda i,j: rng.randrange(q))
        Z = X
        for k in range(1,m):
            X = mm(B,X,A)
            Z = mat(lambda i,j: Z[i][j]+X[i][j])
        if gauss(Z)[0] == 1:
            assert mm(B,Z) == mm(Z,P[h])
            return Z
    raise AssertionError("no checked conjugator")


J = {h: conjugator(h) for h in K}
R = inv(J[y])
T = trans(0,4,1)
D = mm(T,R)
Di = inv(D)
B = {h: mm(D,W[h],Di) for h in K}
assert B[y] == mm(T,P[y],inv(T))
for h in K:
    c = -1 if order(h) == 2 else 1
    z = mm(D,J[h])
    assert gauss(z)[0] == 1 and mm(z,P[h]) == mm(scale(c,B[h]),z)
    assert (tr(P[h]) == 2 and tr(B[h]) == q-2) if c < 0 else tr(P[h]) == tr(B[h])

a = mm(B[y],inv(P[y]))
assert a == mm(T,trans(1,3,-1))
b = mm(P[g],a,inv(P[g]))
assert b == mm(trans(0,5,1),trans(3,2,-1))
assert mm(a,b,inv(a),inv(b)) == trans(1,2,1)
positions = set()
for k in K:
    assert mm(P[k],trans(1,2,1),inv(P[k])) == trans(k[1],k[2],1)
    positions.add((k[1],k[2]))
assert len(positions) == 30
print(json.dumps({
    "field": q, "SL_lift_orders": [len(set(A.values())) for A in (P,B)],
    "tensor_image_center_intersection_orders": [sum(normalized(M)==I for M in rep.values()) for rep in (P,B)],
    "multiplication_checks": 7200, "SL_conjugators_up_to_scalar_checked": len(K),
    "involutions": sum(order(h)==2 for h in K), "involution_traces_mod_7": [2,q-2],
    "isolated_transvection_1_2": True, "elementary_positions": len(positions),
    "aligning_matrix_R": R, "twisted_conjugator_D": D
},indent=2))
