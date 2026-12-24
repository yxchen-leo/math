"""Independent integer checks for Note 09. Python >=3.10, no dependencies.

Cyclotomic coefficients are exact integer tuples modulo Phi_m, with no
reduction modulo a rational prime during the tensor contractions.
"""
from itertools import product
from functools import lru_cache
from math import prod
import json

if not __debug__:
    raise SystemExit("Run without -O.")


class Roots:
    def __init__(self, m):
        self.q = {2: (1,), 3: (1, 1), 7: (1,)*6, 8: (1, 0, 0, 0)}[m]
        self.m = m
        self.d = len(self.q)
        self.zero = (0,)*self.d
        self.one = self.z(1)
        self.roots = [self.one]
        for _ in range(m):
            r = self.roots[-1]
            self.roots.append(tuple(a-r[-1]*b for a, b in zip((0,)+r[:-1], self.q)))
        assert self.roots.pop() == self.one and len(set(self.roots)) == m

    def z(self, a):
        return (a,) + self.zero[1:]

    def root(self, i):
        return self.roots[i % self.m]

    def add(self, x, y):
        return tuple(a+b for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple(a-b for a, b in zip(x, y))

    @lru_cache(None)
    def mul(self, x, y):
        c = [0]*(2*self.d-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                c[i+j] += a*b
        for i in reversed(range(self.d, len(c))):
            for j, a in enumerate(self.q):
                c[i-self.d+j] -= a*c[i]
        return tuple(c[:self.d])

    def times(self, xs):
        r = self.one
        for x in xs:
            r = self.mul(r, x)
        return r

    def total(self, xs):
        r = self.zero
        for x in xs:
            r = self.add(r, x)
        return r


class Model:
    def __init__(self, p, r, ring):
        self.p, self.r, self.R = p, r, ring
        self.q = p**r
        self.m = self.q - 1
        self.P = range(self.q)
        self.B = range(self.m)
        # Elements are base-p digit vectors, little endian. Each list is
        # the orbit of 1 under multiplication by a fixed primitive element.
        # F4, F8 and F9 use X^2+X+1, X^3+X+1, X^2+1 (generator 1+X in F9).
        self.orbit = {3: [1,2], 4: [1,2,3], 8: [1,2,4,3,6,7,5],
                      9: [1,4,6,7,2,8,3,5]}[self.q]
        assert sorted(self.orbit) == list(range(1,self.q))
        self.G = tuple(product(self.P,self.B))
        self.e = (0,0)
        for b, c, x, y in product(self.B,self.B,self.P,self.P):
            assert self.act(b+c,x) == self.act(b,self.act(c,x))
            assert self.act(b,self.add(x,y)) == self.add(self.act(b,x),self.act(b,y))

    def add(self, x, y):
        p = self.p
        return sum(p**i*((x//p**i+y//p**i)%p) for i in range(self.r))

    def act(self, b, x):
        return self.orbit[(self.orbit.index(x)+b)%self.m] if x else 0

    @lru_cache(None)
    def times(self, g, h):
        x,b = g
        y,c = h
        return self.add(x,self.act(b,y)), (b+c)%self.m

    def basis(self, g):
        return {g:self.R.one}

    def convolve(self, f, h):
        v = {}
        for g, x in f.items():
            for j, y in h.items():
                key = self.times(g,j)
                v[key] = self.R.add(v.get(key,self.R.zero),self.R.mul(x,y))
        return {g:x for g,x in v.items() if x != self.R.zero}

    def value(self, f):
        return f.get(self.e,self.R.zero)

    def lam(self, f):
        return self.R.sub(self.value(f),self.R.total(f.values()))

    def monomials(self):
        R = self.R
        assert R.m == self.m
        ys = []
        for i in range(self.r):
            y = {(z,0):R.root(-self.p**i*j) for j,z in enumerate(self.orbit)}
            y[self.e] = R.sub(R.zero,R.total(y.values()))
            for b in self.B:
                for (z,_),a in y.items():
                    assert a == R.mul(R.root(b*self.p**i),y[(self.act(b,z),0)])
            ys.append(y)
        @lru_cache(None)
        def word(alpha):
            f = self.basis(self.e)
            for y,n in zip(ys,alpha):
                for _ in range(n):
                    f = self.convolve(f,y)
            return f
        d = self.r*(self.p-1)
        top = (self.p-1,)*self.r
        u = self.lam(word(top))
        assert any(c%self.p for c in u)
        checked = 0
        for alpha in product(range(d+1),repeat=self.r):
            if sum(alpha) <= d:
                assert self.lam(word(alpha)) == (u if alpha==top else R.zero)
                checked += 1
        # Direct residue check at the prime defined by the chosen generator.
        point = 0
        for i,c in enumerate(u):
            for _ in range(c%self.p):
                point = self.add(point,self.act(i,1))
        assert point
        return word, u, checked

    def three_sites(self, word, u):
        R = self.R
        w = {(x,0):R.z(-1) for x in self.P if x}
        labels = tuple(product(range(2),repeat=self.r))
        @lru_cache(None)
        def powers(i,L,j):
            return tuple((self.p-1)*int((i+h)%3==j) for h in L)
        @lru_cache(None)
        def row(i,L,j,b):
            a = word(powers(i,L,j))
            if i==0:
                a = self.convolve(w,a)
            f = self.convolve(a,self.basis((0,b)))
            phase = sum(self.p**t * powers(h,L,j)[t]
                        for t in range(self.r) for h in range(i+1,3))
            return {g:R.mul(x,R.root(-b*phase)) for g,x in f.items()}
        @lru_cache(None)
        def factor(tag,j,c):
            v = self.basis(self.e)
            for i in range(3):
                v = self.convolve(v,row(i,tag[i],j,c[i]))
            return self.value(v)
        nonzero = 0
        full = 0
        for tag in product(labels,repeat=3):
            match = len(set(tag)) == 1
            good = []
            for j in range(3):
                values = {}
                for c in product(self.B,repeat=3):
                    v = factor(tag,j,c)
                    if match:
                        assert v == (u if sum(c)%self.m==0 else R.zero)
                    if v != R.zero:
                        values[c] = v
                good.append(values)
            total = prod(map(len,good))
            assert total == (self.m**6 if match else 0)
            nonzero += total
            full += self.m**9
        for h in product(self.B,repeat=3):
            d = R.total(R.root(sum(i*j for i,j in zip(h,c)))
                        for c in product(self.B,repeat=3) if sum(c)%self.m==0)
            assert d == R.z(self.m**2 if len(set(h)) == 1 else 0)
        z = R.mul(u,R.z(self.m**2))
        multiple = R.times([z]*3)
        assert any(c%self.p for c in multiple)
        return dict(single_position_contractions=factor.cache_info().currsize,
                    product_entries=full, nonzero=nonzero, tag_count=len(labels),
                    diagonal_length=len(labels)*self.m**3, multiple=multiple)

    def orbit_units(self):
        R = self.R
        assert R.m == self.p
        rows = {}
        # The zero character has stabilizer B. The other orbit is free.
        for s in self.B:
            rows[0,0,0,s] = {(a,s):R.one for a in self.P}
        for i,j in product(self.B,repeat=2):
            rows[1,i,j,0] = {(self.act(i,a),(i-j)%self.m):R.root(-a)
                               for a in self.P}
        assert len(rows) == len(self.G)
        for (t,i,j,s),f in rows.items():
            assert self.value(f)==(R.one if i==j and s==0 else R.zero)
            for (o,h,l,b),v in rows.items():
                g = self.convolve(f,v)
                if o!=t or h!=j:
                    assert not g
                else:
                    row = rows[t,i,l,(s+b)%self.m]
                    assert g == {x:R.mul(R.z(self.q),y) for x,y in row.items()}
        return len(rows)**2


def determinant(matrix):
    n = len(matrix)
    if not n:
        return 1
    return sum((-1)**j*x*determinant([r[:j]+r[j+1:] for r in matrix[1:]])
               for j,x in enumerate(matrix[0]) if x)


def cyclic(n, p):
    # Complement C2 acts by inversion on C_n, n=3 or 9.
    v = [1]+[0]*(n-1)
    cols = []
    for _ in range(n):
        cols.append(v)
        v = [v[i-1]-v[(i+1)%n] for i in range(n)]
    det = determinant(cols)
    assert det%p
    last = [(-1)**(n-1+i)*determinant([r[:i]+r[i+1:] for r in cols[:-1]])
            for i in range(n)]
    assert [sum(a*b for a,b in zip(last,v)) for v in cols]==[0]*(n-1)+[det]
    return dict(determinant=det, linear_functional=last)


def joined(model, info):
    from math import gcd
    R = Roots(3)
    # Three terms for the constant coefficient of xyz over Z[w].
    for x,y,z in product([(1,0),(0,1)],repeat=3):
        a,b = x
        c,d = y
        e,f = z
        assert R.times((x,y,z))[0] == a*c*(e+f)+b*d*(-e+2*f)-(a+b)*(c+d)*f
    # Pick the free orbit in each of three copies. It contributes a cycle
    # of side m^3. Only step sizes with no nontrivial 3-term progressions.
    size = model.m**3
    steps = [0,1] if size==8 else [0,1,3,4]
    for a,b,c in product(steps,repeat=3):
        assert ((a+b-2*c)%size==0) == (a==b==c)
    cells = [(i,z) for i in range(size) for z in steps]
    # Enumerate all mixed triples with matching first two connecting edges.
    nonzero = 0
    for i,a in cells:
        for b,c in product(steps,repeat=2):
            j = (i+a-b)%size
            h = (j+2*b-2*c)%size
            if h == i:
                assert i==j==h and a==b==c
                nonzero += 1
    assert nonzero==len(cells)==info["diagonal_length"]
    s = info["multiple"][0]
    t = model.q**6
    assert gcd(s,t)==1
    if model.q == 4:
        pairs = [((0,0),(0,0)), ((0,1),(0,1)), ((1,0),(2,0)), ((1,1),(1,1))]
        for i,j,h in product(range(4),repeat=3):
            assert (model.times(pairs[i][0],pairs[j][1])==model.times(*pairs[h])) == (i==j==h)
        extra = 1
    else:
        # A two-edge star with four distinct elements at the centre.
        for i,j,h in product(range(4),repeat=3):
            assert (model.G[i]==model.G[j] and model.G[i]==model.G[h]) == (i==j==h)
        extra = 2
    examples = []
    for L in [1,2,3,10]:
        a,b = s**L,t**L
        l = pow(a,-1,b)
        r = (1-l*a)//b
        assert l*a+r*b==1
        examples.append(dict(L=L,copies=3*L+extra, diagonal=len(cells)**L,
                             bezout_coefficients=[l,r]))
    return dict(multipliers=[s,t],free_orbit_diagonal=len(cells),
                extra_copies=extra,examples=examples)


def main():
    report = {}
    for p,r in [(3,1),(2,2),(2,3),(3,2)]:
        u = Model(p,r,Roots(p**r-1))
        word, top, count = u.monomials()
        row = dict(top=top, monomials=count)
        if u.q <= 4:
            row['ordered_product'] = u.three_sites(word,top)
            row['scaled_unit_products'] = Model(p,r,Roots(p)).orbit_units()
            row['joined'] = joined(u,row['ordered_product'])
        report[f'F{u.q}'] = row
    for n in (3,9):
        report[f'C{n}'] = cyclic(n,3)
    print(json.dumps(report,ensure_ascii=False,indent=2))


if __name__=='__main__':
    main()
