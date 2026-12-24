"""Two-mode additive fibers, Theorem T. Exact pair margins and counting."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import Counter


@dataclass(frozen=True)
class Fiber:
    G: int
    h: int
    s: int
    d: int
    r: int
    l: int
    u: int
    v: int
    m: int

    @property
    def L(self):
        return self.s * (self.d + 1) + self.r

    @property
    def k(self):
        return self.L - self.l

    @property
    def zero(self):
        return self.m - (self.G * (self.h + 1) + self.k + self.r + self.u + self.v)

    @property
    def groups(self):
        a, g = divmod(self.l, self.G)
        return {z: n for z, n in [(a+1, g), (a, self.G-g)] if n}

    def __post_init__(self):
        assert self.G > 1 and 0 < self.s <= self.G and 1 <= self.d <= self.h
        assert 0 <= self.r < self.s and 0 <= self.l < self.L
        assert self.h >= 2 and max(self.groups) <= self.h
        assert self.u >= 1 and self.v >= 1 and self.zero >= 0

    def sizes(self):
        A = self.u
        for z, n in self.groups.items():
            A *= comb(self.h, z)**n
        B = self.v * comb(self.G, self.s) * comb(self.h, self.d)**self.s
        return A, B

    def table(self, b):
        """Give multiplicities and exact conditional cell probabilities.

        b is the probability of mode B. Named coordinates in the same group
        are separated from the others before summing over ordered pairs.
        """
        G, h, s, d = self.G, self.h, self.s, self.d
        assert 0 < b < 1
        # Each class has (position count, A probability, B probability).
        classes = {'J': (self.k, Q(1), Q(0)),
                   'Z': (G, Q(0), Q(s,G)),
                   'F': (self.r, Q(0), Q(1)),
                   'U': (self.u, Q(1,self.u), Q(0)),
                   'V': (self.v, Q(0), Q(1,self.v)),
                   'O': (self.zero, Q(0), Q(0))}
        for z, n in self.groups.items():
            classes[z] = (n*h, Q(z,h), Q(s*d,G*h))
        classes = {k:v for k,v in classes.items() if v[0]}
        margin = {i:(1-b)*a+b*c for i, (_,a,c) in classes.items()}
        prob = Counter()
        for i, (count, _, _) in classes.items():
            prob[margin[i]] += count
        assert sum(prob.values()) == self.m
        assert sum(w*y for w,y in prob.items()) == self.L+1
        g1, g2 = Q(s,G), Q(s*(s-1),G*(G-1))
        p = Q(d,h)
        pairs = Counter()
        for i,j in product(classes, repeat=2):
            n, a, c = classes[i]
            N, a2, c2 = classes[j]
            ni = n*(N-int(i==j))
            # Tiles of the two kinds of ordinary groups, or marker and group.
            base1, base2 = a*a2, c*c2
            same = 0
            if isinstance(i,int) and isinstance(j,int):
                if i==j:
                    same = n*(h-1)
                    x = (1-b)*Q(i*(i-1),h*(h-1)) + b*g1*Q(d*(d-1),h*(h-1))
                    pairs[margin[i],margin[j],x] += same
                base2 = g2*p*p
            elif (isinstance(i,int) and j=='Z') or (i=='Z' and isinstance(j,int)):
                same = n if i!='Z' else N
                pairs[margin[i],margin[j],b*g1*p] += same
                base2 = g2*p
            elif i==j=='Z':
                base2 = g2
            elif i==j and i in ('U','V'):
                base1 = base2 = Q(0)
            assert ni >= same
            if ni > same:
                pairs[margin[i],margin[j],(1-b)*base1+b*base2] += ni-same
        assert sum(pairs.values()) == self.m*(self.m-1)
        assert sum(n*x for (_,_,x),n in pairs.items()) == self.L*(self.L+1)
        for (a,c,x),n in pairs.items():
            assert 0 <= x <= min(a,c) and x >= a+c-1
            assert n == pairs[c,a,x]
        return prob,pairs

    def integer_form(self):
        """Encode the exact linear constraints as a single equation, for small tests."""
        assert self.m < 100
        m = self.m
        # J first, then ordinary groups, markers, fillers, U, V, fixed zero.
        offset = self.k+self.G*self.h
        fill = offset+self.G
        U = fill+self.r
        V = U+self.u
        end = V+self.v
        eq = []
        for i in range(1,self.k):
            eq.append(({i:1,0:-1},0))
        eq.append(({**{i:1 for i in range(offset,fill)},0:self.s},self.s))
        for g in range(self.G):
            z = self.l//self.G + int(g<self.l%self.G)
            start = self.k+g*self.h
            eq.append(({**{i:1 for i in range(start,start+self.h)},0:-z,offset+g:-self.d},0))
        for i in range(fill,U):
            eq.append(({i:1,0:1},1))
        eq.append(({**{i:1 for i in range(U,V)},0:-1},0))
        eq.append(({**{i:1 for i in range(V,end)},0:1},1))
        for i in range(end,m):
            eq.append(({i:1},0))
        M = 2+max(sum(map(abs,row.values()))+abs(rhs) for row,rhs in eq)
        W = [sum(M**j*row.get(i,0) for j,(row,rhs) in enumerate(eq)) for i in range(m)]
        w = sum(M**j*rhs for j,(row,rhs) in enumerate(eq))
        T = sum(map(abs,W))+abs(w)+1
        return [x+T for x in W],w+T*(self.L+1)


def brute(model):
    """Independent check against the exact encoded equation."""
    m = model.m
    assert m <= 20
    weights, target = model.integer_form()
    assert min(weights)>0
    rows=[x for x in product((0,1),repeat=m) if sum(j*k for j,k in zip(weights,x))==target]
    A,B=model.sizes()
    assert len(rows)==A+B and sum(x[0] for x in rows)==A
    assert all(sum(x)==model.L+1 for x in rows)
    margin=[Q(sum(x[i] for x in rows),len(rows)) for i in range(m)]
    actual=Counter((margin[i],margin[j],Q(sum(x[i]*x[j] for x in rows),len(rows)))
                   for i,j in product(range(m),repeat=2) if i!=j)
    assert model.table(Q(B,A+B))==(Counter(margin),actual)
    return dict(m=m,weights=weights,target=target,A=A,B=B)
