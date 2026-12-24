"""Exact symbolic checks for selected identities in the proof. Run with Python and SymPy."""
from itertools import product
from sympy import I, Matrix, Poly, cancel, expand, eye, symbols, zeros

t, s = symbols("t s")
if not __debug__:
    raise RuntimeError("Run without the -O flag so the assertions are enabled.")


def same(A, B):
    assert A.shape == B.shape
    assert all(cancel(x) == 0 for x in A - B)


def bar(A):
    return A.applyfunc(lambda z: z.subs(t, -1/t))


def upper(z):
    return Matrix([[1, z], [0, 1]])


# Section 5 and the lattice description of Section 6
delta = t + 1/t
W = Matrix([[0, 1], [-1, 0]])
A = Matrix([[-delta**2, 1 + 2*delta], [1 - 2*delta, 4]])
M = Matrix([[1 + 2*t, 2], [delta*t, delta]])
same(bar(A).T, A)
assert cancel(A.det()) == -1 and cancel(M.det() - delta) == 0
same(W * bar(A) * bar(M), M)
same(bar(M).T * A * M, delta*W)
a0, a1, b0, b1 = symbols("a0 a1 b0 b1")
a, b = a0 + a1*t, b0 + b1*t
assert cancel((b.subs(t, -1/t)*a - a.subs(t, -1/t)*b)/delta - b0*a1 + b1*a0) == 0
print("Twisted Gram matrix, fixed columns and determinant identities verified.")

# Section 6. All group computations use Gaussian integers.
C = Matrix([[1 + 2*I, 2], [2, 1 - 2*I]])
S, T, P, U = -W, upper(1), upper(I), upper(2*I)
B = Matrix([[1 + 2*s, 4], [-s**2, 1 - 2*s]])
assert expand(B.det()) == 1
same(B.subs(s, 2*I), C*C)
R = [eye(2), P, P*S, P*S*T, P*S*P, P*S*T*P, P*S*P*S, P*S*P*S*P]
L = U*S*U.inv()
F, G = L*S, upper(1 + 2*I)*S*upper(1 - 2*I)
E = eye(2)
table = [
    [(0, S),            (0, T),        (1, E)],
    [(2, E),            (1, T),        (0, U)],
    [(1, -E),           (3, E),        (4, E)],
    [(3, T.inv()*C),    (2, C.inv()),  (5, E)],
    [(6, E),            (5, E),        (2, F)],
    [(5, -C.inv()*G),   (4, C.inv()),  (3, F)],
    [(4, -E),           (6, G),        (7, E)],
    [(7, F*L),          (7, G),        (6, -F*U.inv())],
]


def over_order(X):
    return all(z.expand().as_real_imag()[1] % 2 == 0 for z in X)


for k, row in enumerate(table):
    for (j, Y), X in zip(row, [S, T, P]):
        same(R[k]*X, Y*R[j])
        assert over_order(Y)
    for j in range(k):
        assert not over_order(R[k]*R[j].inv())
for col in zip(*table):
    assert sorted(j for j, _ in col) == list(range(8))
print("All 24 rewrite identities, inverse transitions, 8 distinct cosets and the lift of C^2 verified.")

# Construction of the even unimodular lattice of rank eight
H = Matrix([[1, j % 2, j//2 % 2, j//4] for j in range(8)]).T
code = set()
for bits in product(range(2), repeat=8):
    if all(e % 2 == 0 for e in H*Matrix(bits)):
        code.add(bits)
assert len(code) == 16 and {sum(b) for b in code} == {0, 4, 8}
for v, w in product(code, repeat=2):
    assert sum(a*b for a, b in zip(v, w)) % 2 == 0
assert 2**8 == len(code)**2
X = zeros(8, 3)
for j, (a, b) in enumerate([(0, 1), (2, 4), (3, 6)]):
    X[a, j], X[b, j] = 1, t
same(2*bar(X).T*X, zeros(3))
Y = H * X
d = Poly(Y[[0, 1, 3], :].det(), t, modulus=2)
assert d == Poly(t*(1 + t), t, modulus=2)
assert Y[[1, 2, 3], :].subs(t, 1).det() % 2 == 1
print("Code weights and orthogonality, isotropy of all three columns and both minors verified.")
