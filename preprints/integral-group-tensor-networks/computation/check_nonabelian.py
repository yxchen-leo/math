"""Exact small models for ordered products, lifted bases and moment thinning.

Run with Python 3.10 or newer, with assertions enabled. No external packages.
The ring of coefficients is (Z/m)[w]/(w^2+w+1) for m a power of 2,
and Z/m for m a power of 3. We use the cyclic extension generator in S3
and A4 as a transposition and a 3-cycle, respectively.
"""
from functools import lru_cache
from itertools import product
import json

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


class Ring:
    def __init__(self, p, b):
        self.p, self.b, self.m = p, b, p**b
        self.size = self.m ** (2 if p == 2 else 1)
        self.root = self.m if p == 2 else self.m - 1
        self.minus = self.m - 1
        self.order = 3 if p == 2 else 2
        assert self.pow(self.root, self.order) == 1
        assert self.unit(self.root) and self.root != 1

    def pack(self, a, b):
        return a % self.m + self.m * (b % self.m)

    @lru_cache(None)
    def add(self, a, b):
        return self.pack(a % self.m + b % self.m, a // self.m + b // self.m)

    @lru_cache(None)
    def mul(self, a, b):
        i, j, u, v = a % self.m, a // self.m, b % self.m, b // self.m
        return self.pack(i*u-j*v, i*v+j*u-j*v)

    def pow(self, a, e):
        assert e >= 0
        u = 1
        while e:
            if e % 2:
                u = self.mul(u, a)
            a, e = self.mul(a, a), e//2
        return u

    @lru_cache(None)
    def inv(self, a):
        return next(b for b in range(self.size) if self.mul(a, b) == 1)

    def multiple(self, a):
        return a % self.p == (a // self.m) % self.p == 0

    def unit(self, a):
        return not self.multiple(a)


def compose(a, b):
    return tuple(a[x] for x in b)


class Algebra:
    def __init__(self, name, ring):
        self.name, self.r = name, ring
        if name == 'S3':
            z = (0, 1, 2)
            gen = (1, 2, 0)
            self.base = (z, gen, compose(gen, gen))
            t, self.h = (1, 0, 2), 2
        elif name == 'A4':
            z = (0, 1, 2, 3)
            self.base = (z, (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
            t, self.h = (1, 2, 0, 3), 3
        else:
            raise ValueError(name)
        self.count = len(self.base)
        self.group, self.t = [], []
        u = z
        for _ in range(self.h):
            self.t.append(len(self.group))
            self.group.extend(compose(v, u) for v in self.base)
            u = compose(u, t)
        g = self.group
        assert u == z and len(set(g)) == len(g) == (6 if name == 'S3' else 12)
        self.tab = [[g.index(compose(x, y)) for y in g] for x in g]
        assert any(self.tab[i][j] != self.tab[j][i] for i, j in product(range(len(g)), repeat=2))
        self.inds = range(len(g))
        self.zero = (0,) * len(g)
        self.one = self.elt(0)

    def elt(self, i):
        return tuple(int(a == i) for a in self.inds)

    def add(self, a, b):
        return tuple(self.r.add(x, y) for x, y in zip(a, b))

    def scale(self, c, a):
        return tuple(self.r.mul(c, x) for x in a)

    def shift(self, a, c):
        return self.mul(a, self.elt(self.t[c % self.h]))

    def conj(self, a, c):
        return self.mul(self.elt(self.t[c % self.h]), self.shift(a, -c))

    @lru_cache(None)
    def mul(self, a, b):
        v = list(self.zero)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        k = self.tab[i][j]
                        v[k] = self.r.add(v[k], self.r.mul(x, y))
        return tuple(v)

    def prod(self, A):
        w = self.one
        for z in A:
            w = self.mul(w, z)
        return w

    def is_basis(self, rows):
        r = self.r
        n = len(self.group)
        A = list(rows)
        assert len(set(A)) == n
        for j in range(n):
            pivot = next(i for i in range(j, n) if r.unit(A[i][j]))
            A[j], A[pivot] = A[pivot], A[j]
            A[j] = self.scale(r.inv(A[j][j]), A[j])
            for i in range(n):
                if i != j:
                    A[i] = self.add(A[i], self.scale(r.mul(r.minus, A[i][j]), A[j]))
        assert A == [self.elt(i) for i in range(n)]


def pr_partition(k, b):
    # Classes of base-k digit sums mod k have equal moments through 2(b-1).
    d = 2*b-1
    n = k**d
    parts = [[] for _ in range(k)]
    for j in range(n):
        parts[sum((j//k**i) % k for i in range(d)) % k].append(j+1)
    for s in range(2*b-1):
        assert len({sum(j**s for j in c) for c in parts}) == 1
    return tuple(map(len, parts))


def twist(name, p, b, k):
    r = Ring(p, b)
    A = Algebra(name, r)
    h = A.h
    assert h == r.order
    rank = 1 if name == 'S3' else 2
    q = p
    t = tuple(range(h))
    digits = list(product(range(q), repeat=rank))
    X = A.add(A.elt(1), A.scale(r.minus, A.one))
    ys, chars = [], []
    for i in range(1, rank+1):
        character = r.pow(r.root, i)
        y = A.zero
        for c in t:
            y = A.add(y, A.scale(r.pow(character, (-c) % h), A.conj(X, c)))
        y = A.scale(r.inv(h % r.m), y)
        for c in t:
            assert A.conj(y, c) == A.scale(r.pow(character, c), y)
        assert all(r.multiple(z) for z in A.prod([y]*q))
        ys.append(y)
        chars.append(character)

    def monomial(a):
        return A.prod(y for e, y in zip(a, ys) for _ in range(e))
    omega = monomial((q-1,)*rank)[0]
    assert r.unit(omega)
    basis = {(a, c): A.shift(monomial(a), c) for a in digits for c in t}
    A.is_basis(basis.values())

    # Verify (3) on every ordered tuple of station coordinates.
    values, tested = {}, 0
    raw_changed = 0
    for z in product(basis, repeat=k):
        args, cs = zip(*z)
        total = tuple(sum(row[u] for row in args) for u in range(rank))
        local = 1
        for i, c in enumerate(cs):
            for u, chi in enumerate(chars):
                local = r.mul(local, r.pow(chi, c*sum(row[u] for row in args[i+1:])))
        v = A.prod(basis[w] for w in z)
        rhs = A.shift(monomial(total), sum(cs))
        assert v == A.scale(local, rhs)
        raw_changed += int(v != rhs)
        if any(e >= q for e in total):
            assert r.multiple(v[0])
        values[args, cs] = v[0]
        tested += 1
    assert raw_changed > 0

    # Each variable has two k-colour labels. In each copy the exponent q-1
    # splits into one unit at a choice of two neighbouring stations and a
    # fixed contribution q-2 at a designated station of a Prouhet partition.
    sizes = pr_partition(k, b)
    labels = list(product(range(2), repeat=rank))
    def digit(i, lab, j):
        return tuple((q-2)*int(j == i) + int((j+bit) % k == i) for bit in lab)
    invs = {}
    for i, lab, j, c in product(range(k), labels, range(k), t):
        z = 1
        for u, chi in enumerate(chars):
            e = sum(digit(a, lab, j)[u] for a in range(i+1, k))
            z = r.mul(z, r.pow(chi, c*e))
        invs[i, lab, j, c] = r.inv(z)

    checked, changed, mixed, top, single = 0, 0, 0, 0, 0
    # All tuples of quotient letters are checked at each coordinate class.
    # The number of columns with some excess is independent of these letters.
    for labs in product(labels, repeat=k):
        same = len(set(labs)) == 1
        ar = [tuple(digit(i, lab, j) for i, lab in enumerate(labs)) for j in range(k)]
        excess = sum(sizes[j] for j in range(k)
                     if any(sum(a[u] for a in ar[j]) >= q for u in range(rank)))
        if not same:
            assert excess >= b
            mixed += 1
        else:
            assert excess == 0
        for cs in product(t, repeat=k):
            z, uncorrected = 1, 1
            for j in range(k):
                coeff = values[ar[j], cs]
                a = r.mul(coeff, r.inv(omega))
                uncorrected = r.mul(uncorrected, r.pow(a, sizes[j]))
                single_input = a
                for i in range(k):
                    a = r.mul(a, invs[i, labs[i], j, cs[i]])
                if same:
                    assert a == int(sum(cs) % h == 0)
                    # The other copies can take identity quotient letters.
                    # Thus this also tests words supported at just one position.
                    single += int(single_input != a)
                    top += 1
                z = r.mul(z, r.pow(a, sizes[j]))
            assert z == int(same and sum(cs) % h == 0)
            changed += int(uncorrected != z)
            checked += 1
    assert single > 0
    return dict(group=name, p=p, modulus=r.m, k=k, copies=sum(sizes),
                basis_tuples=tested, tuples_affected_by_twist=raw_changed,
                mixed_label_tuples=mixed, tensor_products_checked=checked,
                aligned_per_column_checks=top, constant_corrections=changed,
                one_position_corrections=single)


def reverse(name, p, b):
    r = Ring(p, b)
    A = Algebra(name, r)
    h = A.h
    assert p == h
    # Primitive idempotents of the normal subgroup of order prime to p.
    inv = r.inv(A.count % r.m)
    trivial = A.scale(inv, tuple(int(i < A.count) for i in A.inds))
    if name == 'S3':
        u = tuple(r.pow(r.root, (-i) % 3) if i < 3 else 0 for i in A.inds)
    else:
        u = (1, 1, r.minus, r.minus) + (0,)*8
    orbit = [A.conj(A.scale(inv, u), i) for i in range(h)]
    z = trivial
    for v in orbit:
        z = A.add(z, v)
    assert z == A.one
    units = {(i, j): A.shift(orbit[i], i-j) for i, j in product(range(h), repeat=2)}
    small = [A.shift(trivial, i) for i in range(h)]
    A.is_basis(list(units.values()) + small)
    for i, j in product(range(h), repeat=2):
        assert A.mul(small[i], small[j]) == small[(i+j) % h]
        assert units[i, j][0] == (inv if i == j else 0)
        for s in range(h):
            assert A.mul(small[s], units[i, j]) == A.zero == A.mul(units[i, j], small[s])
        for a, c in product(range(h), repeat=2):
            assert A.mul(units[i, j], units[a, c]) == (units[i, c] if a == j else A.zero)
    return dict(group=name, p=p, modulus=r.m, dimension=len(A.group),
                decomposition=f'R[C{h}] + Mat_{h}(R)', basis_pairs=len(A.group)**2)


def main():
    out = dict(ordered=[], blocks=[])
    for name, p, ell in [('S3', 3, 2), ('A4', 2, 3)]:
        for b in [1, 2, 3]:
            for k in [3, 4]:
                out['ordered'].append(twist(name, p, b, k))
            out['blocks'].append(reverse(name, ell, b))
    out['totals'] = {f: sum(q[f] for q in out['ordered']) for f in
                     ['basis_tuples', 'tuples_affected_by_twist', 'tensor_products_checked',
                      'aligned_per_column_checks', 'constant_corrections', 'one_position_corrections']}
    out['totals']['block_products'] = sum(q['basis_pairs'] for q in out['blocks'])
    print(json.dumps(out, indent=2))

if __name__ == '__main__':
    main()
