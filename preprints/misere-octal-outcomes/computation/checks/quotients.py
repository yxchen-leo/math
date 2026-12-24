"""Exact finite-monoid and integer-rank checks. Python 3.10+, standard library."""
from itertools import product
from pathlib import Path
from collections import deque
import csv
import monoid


def determinant(matrix):
    # Fraction-free elimination, with exact divisions checked.
    a = [list(row) for row in matrix]
    n = len(a)
    sign, divisor = 1, 1
    for k in range(n-1):
        j = next((i for i in range(k, n) if a[i][k]), None)
        if j is None:
            return 0
        if j != k:
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                x, rem = divmod(a[i][j]*pivot - a[i][k]*a[k][j], divisor)
                if rem:
                    raise ArithmeticError("inexact division")
                a[i][j] = x
            a[i][k] = 0
        divisor = pivot
    return sign*a[-1][-1]


class Bounded:
    def __init__(self, m):
        self.m = m
        self.k = (m-1)//2
        self.d = max(0, self.k-1)
        self.b = max(1, self.d)
        self.id = (0, 0, 0)
        self.gen = [self.heap(i) for i in range(1, m+1)]
        self.reps = {self.id: ()}
        queue = deque([self.id])
        while queue:
            a = queue.popleft()
            for i, g in enumerate(self.gen, 1):
                x = self.mul(a, g)
                if x not in self.reps:
                    self.reps[x] = self.reps[a]+(i,)
                    queue.append(x)
        self.states = list(self.reps)
        self.matrix = [[int(self.p(self.mul(a, b))) for b in self.states] for a in self.states]

    def cap(self, f):
        return f if f < self.b else self.b + (f-self.b)%2

    def heap(self, h):
        if not 1 <= h <= self.m:
            raise ValueError(h)
        return self.cap(h//2), h%2, max(0, h//2-1) if h%2 else 0

    def mul(self, a, b):
        f, t, r = a
        g, u, s = b
        return self.cap(f+g), (t+u)%2, max(0, r-g, s-f)

    def evaluate(self, heaps):
        a = self.id
        for h in heaps:
            a = self.mul(a, self.heap(h))
        return a

    @staticmethod
    def p(a):
        f, t, r = a
        return t == 1 if not f else t == 0 and f%2 == int(r > 0)

    def formula(self):
        if self.m == 1:
            return 2, 2
        if not self.d:
            return 6, 5
        return 4*self.k + 2*((self.k-2)**2//4), 4*self.k

    def check(self):
        q, rank = self.formula()
        assert len(self.states) == q
        assert len({tuple(row) for row in self.matrix}) == q
        for a, ar in self.reps.items():
            assert self.evaluate(ar) == a
            for b, br in self.reps.items():
                f = sum(h//2 for h in ar+br)
                l = max([0]+[h//2 for h in ar+br if h%2])
                expected = self.cap(f), sum(ar+br)%2, max(0, 2*l-f-1)
                assert self.mul(a, b) == expected and expected in self.reps
        # The rows with R=0 and one row per positive R for each parity
        # supply a unimodular minor. Every other row is an integral
        # linear combination of them.
        if self.m == 1:
            selected = self.states
        elif not self.d:
            selected = [a for a in self.states if a[:2] != (0, 1)]
        else:
            selected = [a for a in self.states if not a[2]]
            named = {}
            for a in self.states:
                f, t, r = a
                if r and (t, r) not in named:
                    named[t, r] = a
                    selected.append(a)
            rows = dict(zip(self.states, self.matrix))
            for a in self.states:
                f, t, r = a
                if r:
                    g, _, _ = named[t, r]
                    assert f%2 == g%2
                    assert all(x-y == z-w for x,y,z,w in zip(
                        rows[a], rows[f,t,0], rows[g,t,r], rows[g,t,0]))
        assert len(selected) == rank
        minor = [[int(self.p(self.mul(a, b))) for b in selected] for a in selected]
        det = determinant(minor)
        assert abs(det) == 1
        if rank == 5:
            assert determinant(self.matrix) == 0
        return self.m, self.k, q, rank, det


def check_bridge():
    players = range(8)
    mat = [[int(monoid.mul(a,b) in monoid.P) for b in players] for a in players]
    assert determinant(mat) == 1
    reps = [(), (1,), (9,), (9,1), (4,4), (14,), (1,4), (4,)]
    conv = {1:(1,), 4:(3,), 9:(5,), 14:(4,1)}
    for m in [5, 6]:
        q = Bounded(m)
        image = [q.evaluate(sum((conv[x] for x in v), ())) for v in reps]
        assert set(image) == set(q.states)
        for a,b in product(players, repeat=2):
            assert image[monoid.mul(a,b)] == q.mul(image[a], image[b])
            assert (a in monoid.P) == q.p(image[a])
    print("0.552/3 matrix det 1, both outcome-monoid isomorphisms OK")


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise SystemExit("do not use -O")
    check_bridge()
    rows = [Bounded(m).check() for m in range(1, 42)]
    print("0.734/5 cutoffs 1..41, distinct rows and unimodular rank witnesses OK")
    if "--save" in sys.argv:
        with Path(__file__).with_name("quotients.csv").open("w", encoding="utf8", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["heap_cap", "K", "distinct_classes", "all_field_rank", "minor_determinant"])
            w.writerows(rows)
