"""Exact state computation for the two difficult residue classes modulo four.

Only the Python standard library is needed. The state index reads the binary
digits of i, starting with the least significant digit. The two Hankel sizes
are 4*i+4 and 4*i+5. Run without -O so the internal checks execute.
"""
from collections import Counter
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("The state proof requires assertions.")


class Poly(dict):
    """Finite sum of c z^i x^j over Z/8Z with j possibly negative."""
    def __init__(self, val):
        if isinstance(val, int):
            val = {(0, 0): val}
        super().__init__((ij, v % 8) for ij, v in val.items() if v % 8)

    def __add__(self, other):
        d = Counter(self)
        d.update(Poly(other))
        return Poly(d)

    __radd__ = __add__

    def __neg__(self):
        return Poly({ij: -a for ij, a in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        d = Counter()
        other = Poly(other)
        for (i, j), a in self.items():
            for (k, l), b in other.items():
                d[i+k, j+l] += a*b
        return Poly(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        return self * (self ** (n-1)) if n else Poly(1)

    def section(self, digit):
        return Poly({(i//2, j//2): a for (i, j), a in self.items()
                     if i % 2 == digit and j % 2 == 0})


x = Poly({(0, 1): 1})
y = Poly({(0, -1): 1})
z = Poly({(1, 0): 1})
rho = 1 + x + x*x
g = y**4 * rho
D1 = (1+z) * ((1-z)**2 - g**2*z)
D2 = 1 - g*z - z**2
D = D1 * D2
num = (1+2*x)*(1-z)*D2 + 2*(1+y)*(g*z + z**2 - z**3)
aux = 2*y**4*(1-z)*D2
M = rho**3 * D**4
A = M * rho
B = M * x**3
assert A*A == Poly({(2*i, 2*j): a for (i, j), a in A.items()})


def init(numerator):
    return join(Poly(0), numerator * rho**4 * D**3)


def join(p, q):
    result = {(k, i, j): a for k, f in enumerate((p, q)) for (i, j), a in f.items()}
    assert all(0 <= i <= 20 and -48 <= j <= 9 for k, i, j in result)
    return result


def split(v):
    return [Poly({(i, j): a for (k, i, j), a in v.items() if k == l}) for l in range(2)]


def sections(v):
    p, q = split(v)
    u, w = A*p + M*q, B*q
    return [join(u.section(d), w.section(d)) for d in (0, 1)]


def convolution(u, v):
    return [sum(u[k] * v[i-k] for k in range(i+1)) % 8 for i in range(49)]


psi = [1]
for n in range(1, 49):
    h = psi[(n-3)//2] if n >= 3 and n % 2 else 0
    psi.append((h-psi[n-1]-(psi[n-2] if n >= 2 else 0)) % 8)
inv = [1, 7, 0]*17
r = convolution(inv, inv)
r = convolution(r, r)
series = [r, convolution(r, psi)]


def output(v):
    return sum(a*series[k][-j] for (k, i, j), a in v.items() if i == 0 and j <= 0) % 8


def add_scaled(u, factor, v):
    for j, a in v.items():
        val = (u.get(j, 0) + factor*a) % 8
        if val:
            u[j] = val
        else:
            u.pop(j, None)


def span(start, children, observe):
    """Build generators G and coordinates c, T of start and both images.

    The generators need not be independent. A coefficient with lower
    2-adic valuation can replace an old pivot. We retain both generators.
    Each addition strictly improves one pivot, so termination is finite.
    All returned representations are verified by recombination.
    """
    pivots = {}
    generators = []

    def express(v):
        w = dict(v)
        terms = {}
        while w:
            j = min(w)
            a = w[j]
            if j in pivots:
                d, k = pivots[j]
                if a % d == 0:
                    terms[k] = a//d
                    add_scaled(w, -terms[k], generators[k])
                    continue
            d = a & -a
            k = len(generators)
            unit = a//d
            assert unit*unit % 8 == 1
            pivots[j] = d, k
            g0 = {}
            add_scaled(g0, unit, w)
            assert g0[j] == d
            generators.append(g0)
            terms[k] = unit
            break
        check = {}
        for j, a in terms.items():
            add_scaled(check, a, generators[j])
        assert v == check
        return terms

    initial = express(start)
    matrices, values = [], []
    for v in generators:
        matrices.append([express(y0) for y0 in children(v)])
        values.append(observe(v))
    return initial, matrices, values


def dot(row, values):
    return sum(values[k]*a for k, a in row.items()) % 8


def dual_rows(T, f):
    """The two pullbacks of a linear form on generator coordinates."""
    for d in range(2):
        w = {}
        for i, data in enumerate(T):
            t = sum(a*f.get(j, 0) for j, a in data[d].items()) % 8
            if t:
                w[i] = t
        yield w


def reachable(numerator):
    a0, T, f = span(init(numerator), sections, output)
    ii, U, w0 = span({i: a for i, a in enumerate(f) if a},
        lambda w: dual_rows(T, w),
        lambda w: sum(w.get(j, 0)*a for j, a in a0.items()) % 8)
    w0 = tuple(w0)
    states = [w0]
    lookup = {w0: 0}
    table = []
    for w in states:
        row = [dot(ii, w)]
        for d in (0, 1):
            v = tuple(dot(t[d], w) for t in U)
            if v not in lookup:
                lookup[v] = len(states)
                states.append(v)
            row.append(lookup[v])
        table.append(row)
    print("generators, dual, states", len(T), len(U), len(table))
    assert all(o == table[i][0] for o, i, j in table)
    return table


def minimize(tab):
    """Reachable states use the same order as before quotienting."""
    colors = [0]*len(tab)
    while True:
        ids = {}
        nxt = [ids.setdefault((o, colors[a], colors[b]), len(ids)) for o, a, b in tab]
        if colors == nxt:
            break
        colors = nxt
    out = [None]*(max(colors)+1)
    for k, (o, a, b) in enumerate(tab):
        row = [o, colors[a], colors[b]]
        assert out[colors[k]] in (None, row)
        out[colors[k]] = row
    assert colors[0] == 0
    return out


def run(table, i):
    assert i >= 0
    state = 0
    while i:
        state = table[state][1 + i % 2]
        i //= 2
    return table[state][0]


def reverse(table):
    """Read from the most significant digit, allowing initial zeroes."""
    initial = tuple(o for o, a, b in table)
    states, lookup, new = [initial], {initial: 0}, []
    for s in states:
        row = [s[0]]
        for d in [1, 2]:
            v = tuple(s[r0[d]] for r0 in table)
            if v not in lookup:
                lookup[v] = len(states)
                states.append(v)
            row.append(lookup[v])
        new.append(row)
    assert new[0][1] == 0
    return new


def counts(table, weights):
    v = [0]*len(table)
    for x0, (_, a, b) in zip(weights, table):
        v[a] += x0
        v[b] += x0
    return v


def distribution(table):
    msb = reverse(table)
    # Find candidate integer weights. Only the exact equalities below are used.
    w = [1]+[0]*(len(msb)-1)
    for _ in range(96):
        w = counts(msb, w)
    p = [(a+2**86)//2**87 for a in w]
    assert sum(p) == 512
    assert counts(msb, p) == [2*a for a in p]
    support = {i for i, a in enumerate(p) if a}
    assert all(msb[i][d] in support for i in support for d in (1, 2))
    # A common endpoint after the same number of steps from *all* states
    # gives a strict contraction on probability differences.
    e = [{j} for j in range(len(msb))]
    for h in range(1, 65):
        e = [e[a] | e[b] for _, a, b in msb]
        meet = set.intersection(*e)
        if meet:
            break
    assert meet
    a = Counter()
    for (o, _, _), t in zip(msb, p):
        a[o] += t
    assert a == {0: 128, 2: 128, 4: 128, 6: 128}
    print("MSB states, support, common length, endpoint",
          len(msb), len(support), h, min(meet))
    print("stationary integer weights", sorted(Counter(p).items()))
    print("weights by output", sorted(a.items()))


def verify():
    q = reachable(aux)
    assert all(o == 4 for o, a, b in q)
    full = reachable(num*y**3)
    vals = [[(o+6) % 8, a, b] for o, a, b in full]
    assert all(o in (0, 2, 4, 6) for o, a, b in vals)
    first = minimize([[int(o % 4 == 0), a, b] for o, a, b in vals])
    sharp = minimize([[2 if o % 4 else o, a, b] for o, a, b in vals])
    print("residue, first test, second test", len(vals), len(first), len(sharp))
    assert (len(vals), len(first), len(sharp)) == (272, 18, 130)
    distribution(vals)
    return {"first": first, "pair": sharp, "residue": vals}


if __name__ == "__main__":
    result = verify()
    f = Path(__file__).with_name("transitions.json")
    if f.exists():
        assert json.loads(f.read_text(encoding="utf-8")) == result
        print("Stored tables agree exactly.")
    else:
        f.write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="utf-8")
        print("Transition tables written.")
