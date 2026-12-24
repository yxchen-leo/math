"""Exact arithmetic checks for the finite action in Part IV of the paper.

All computations take place in the integers, Z/q, or Z[T]/Phi_q(T).
They test the auxiliary identities in specific examples, not the infinite
group or the nonvanishing of the balanced tensor.
Run with Python 3.10 or later. No external packages are required.
"""
from itertools import product
from math import gcd


def check(p, b):
    assert p >= 2 and all(p % z for z in range(2, p))
    c = 2 if p == 2 else 1
    q, r, n = p ** (b + c), 1 + p**c, p**b
    d, step = q - q // p, q // p
    assert n >= 6 and gcd(r, q) == 1
    orbit = [pow(r, j, q) for j in range(n)]
    assert set(orbit) == set(range(1, q, p**c))
    assert pow(r, n, q) == 1

    # Basis 1, ..., T^(d-1). For d <= i < q use the one relation
    # Phi_q(T) = 1 + T^step + ... + T^((p-1)*step).
    def vector(terms):
        w = [0] * d
        for j, a in terms:
            j %= q
            if j < d:
                w[j] += a
            else:
                for l in range(p - 1):
                    w[j - d + step * l] -= a
        return tuple(w)

    def mono(j, a=1):
        return vector([(j, a)])

    def act(v, i=0, j=0):
        return vector((i + t * pow(r, j, q), a) for t, a in enumerate(v) if a)

    for i in range(d):
        v = mono(i)
        assert act(v, q) == v and act(v, 0, n) == v
        assert act(act(v, 1), 0, 1) == act(act(v, 0, 1), r)

    # Check projections on each of the six input positions.
    for i, t in product(range(6), repeat=2):
        actual = vector((a * (t - i), 1) for a in orbit)
        assert actual == mono(0, n if t == i else 0)

    # Multiply the polynomial sum of geometric quotients by 1-T^s.
    for s in [1, r]:
        quot = vector((s * t, 1) for j in range(p) for t in range(step * j))
        assert tuple(x - y for x, y in zip(quot, act(quot, s))) == mono(0, p)

    # Check the extra coordinate congruence for every element of P.
    z = tuple(pow(r, -i, q) for i in range(n))
    assert z[0] == 1
    for j, a in enumerate(orbit):
        shifted = z[-j:] + z[:-j] if j else z
        assert shifted == tuple(a * u % q for u in z)
        for i in range(q):
            w = tuple(i * u % q for u in z)
            assert tuple((u + v) % q for u, v in zip(w, shifted)) == tuple(
                ((i + a) % q) * t % q for t in z
            )
            assert ((all(x == 0 for x in w) and j == 0) == (i == 0 and j == 0))

    # Independent semidirect product calculation. In the initial block use
    # T^t as vector for Y. The two extra blocks are tested modulo q and n.
    zero = mono(0, 0)
    blank = (0,) * n
    identity = (zero, blank, 0, 0, 0)

    def compose(g, h):
        u, w, t, i, j = g
        v, a, b0, i0, j0 = h
        u1 = tuple(u0 + v0 for u0, v0 in zip(u, act(v, i, j)))
        w1 = tuple((w[k] + a[(k-j) % n]) % q for k in range(n))
        i1, j1 = (i + orbit[j] * i0) % q, (j + j0) % n
        t1 = (t + b0) % n
        assert w1 == tuple(i1 * value % q for value in z) and t1 == j1
        return u1, w1, t1, i1, j1

    def word(*letters):
        out = identity
        for a0 in letters:
            out = compose(out, a0)
        return out

    x = (zero, z, 0, 1, 0)
    xi = (zero, tuple((-u) % q for u in z), 0, q-1, 0)
    assert word(x, xi) == word(xi, x) == identity
    for t in range(6):
        y = (mono(t), blank, 1, 0, 1)
        yi = (mono(orbit[-1] * t, -1), blank, n-1, 0, n-1)
        assert word(y, yi) == word(yi, y) == identity
        w = word(y, x, yi, *([xi] * r))
        assert w[0] == vector([(t, 1), (t+r, -1)]) and w[3:] == (0, 0)
        wi = tuple(-u for u in w[0]), tuple((-u) % q for u in w[1]), 0, 0, 0
        expected = vector([(t+1, 1), (t+r+1, -1), (t, -1), (t+r, 1)])
        assert word(x, w, xi, wi) == (expected, blank, 0, 0, 0)
    cost = 6 * d * (b + 2)
    print(f"p={p:2}, b={b}, q={q:4}, N={n:3}, d={d:4}, index exponent <= {cost:5}, OK")


if __name__ == "__main__":
    for pair in [(2, 3), (2, 4), (3, 2), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]:
        check(*pair)
