"""Exact, dependency-free computations for bicentric 33-gons.

Python 3.10 or newer. Run without -O. Field generators and Tate data are from
M. van Hoeij (2012), LowDegreePlaces_61_80, via the point census 1.66.16.a
at revision dca0c196ae2bc3ffc09319b03171bba7323c1d16. The field, signs and
point order are checked below. All polynomial coefficient lists begin at x^0.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise ValueError("Please run without -O")

M = [1, -3, -9, 53, -107, 133, -61, -163, 311,
     -163, -61, 133, -107, 53, -9, -3, 1]
B = [252125, -2248050, 7577983, -13240399, 13849829, -3512832, -20938560,
     35579379, -17613498, -8306784, 16176693, -12619820, 6179797, -1054156, -350802, 117946]
C = [-51263, 125406, 235333, -997386, 1634111, -1955222, -334468, 4102078, -3557524,
     -13952, 1610789, -1550238, 947575, -217884, -47978, 20490]
Z = [239, -276, 270, -174, -33, 74, -17, -3, 1]

def eval_at(poly, t):
    a = 0
    for c in reversed(poly):
        a = a*t + c
    return a

class Box:
    """Closed rational intervals with outward rounding at square roots."""
    def __init__(self, l, r=None):
        self.l = F(l)
        self.r = self.l if r is None else F(r)
        assert self.l <= self.r

    def __add__(self, t):
        t = box(t)
        return Box(self.l + t.l, self.r + t.r)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.r, -self.l)

    def __sub__(self, t):
        return self + (-box(t))

    def __rsub__(self, t):
        return -self + t

    def __mul__(self, t):
        t = box(t)
        prod = [i*j for i in (self.l, self.r) for j in (t.l, t.r)]
        return Box(min(prod), max(prod))

    __rmul__ = __mul__

    def __truediv__(self, t):
        t = box(t)
        assert t.l*t.r > 0
        return self*Box(1/t.r, 1/t.l)

    def __rtruediv__(self, t):
        return box(t)/self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        v = Box(1)
        for _ in range(n):
            v = v*self
        return v

    def inside(self, u, v):
        return F(u) < self.l <= self.r < F(v)

def box(t):
    return t if isinstance(t, Box) else Box(t)

def sqrt(t, digits=50):
    t = box(t)
    assert t.l >= 0
    D = 10**digits
    return Box(F(isqrt(int(t.l*D**2)), D), F(isqrt(int(t.r*D**2))+1, D))

def branch():
    h = sqrt(5)
    p, q, r = 3*(h-1)/2, -4-5*h, (-13-h)/2
    R = 7+3*h
    a = (p + sqrt(p*p-4*(q-R)))/2
    e = (a*R-r)/(2*a-p)
    z = (-a - sqrt(a*a-4*e))/2
    t = (z+sqrt(z*z-4))/2
    assert z.inside('-4.40', '-4.39')
    assert t.inside('-0.240411', '-0.240410')
    b = eval_at(B,t)/207
    c = eval_at(C,t)/207
    assert b.inside(7042,7043) and c.inside(-229,-228)
    A = (1-c)**2 - 4*b
    D = -(1-c)*b
    L = b*b
    delta = A*A*b**3 - 8*D**3 - 27*L**2 + 9*A*D*L
    assert delta.inside(2*10**20,3*10**20)
    return t

def trim(q):
    q = list(q)
    while q and not q[-1]:
        q.pop()
    return q

def add(p,q):
    v = [F(0)]*max(len(p),len(q))
    for a in [p,q]:
        for i,c in enumerate(a):
            v[i] += c
    return trim(v)

def neg(p):
    return [-x for x in p]

def mul(p,q):
    if not p or not q:
        return []
    v = [F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                v[i+j] += a*b
    return trim(v)

def divmod_q(p,q):
    assert q and q[-1]
    p = trim(map(F,p))
    v = [F(0)]*max(len(p)-len(q)+1,0)
    while len(p) >= len(q):
        i = len(p)-len(q)
        v[i] = p[-1]/q[-1]
        for j,b in enumerate(q):
            p[i+j] -= v[i]*b
        p = trim(p)
    return trim(v), p

def mod(p):
    return divmod_q(p,M)[1]

def invert(p):
    # Every denominator must be a unit modulo M. Irreducibility is not assumed.
    g,h,u,v = M,p,[],[F(1)]
    while h:
        a,r = divmod_q(g,h)
        g,h,u,v = h,r,v,add(u,neg(mul(a,v)))
    assert len(g)==1
    w = [F(e)/g[0] for e in u]
    assert mod(mul(w,p)) == [1]
    return w

class A:
    def __init__(self,p):
        self.p = mod(p if isinstance(p,list) else [F(p)])

    def __add__(self,t):
        return A(add(self.p,elt(t).p))

    __radd__ = __add__

    def __mul__(self,t):
        return A(mul(self.p,elt(t).p))

    __rmul__ = __mul__

    def __neg__(self):
        return A(neg(self.p))

    def __sub__(self,t):
        return self + (-elt(t))

    def __rsub__(self,t):
        return -self + t

    def __truediv__(self,t):
        return self*A(invert(elt(t).p))

    def __pow__(self,n):
        assert n >= 0
        r = A(1)
        for _ in range(n):
            r = r*self
        return r

    def __eq__(self,t):
        return self.p == elt(t).p

def elt(t):
    return t if isinstance(t,A) else A(t)

def check_parameter():
    # M(X) = X^8 Z(X+1/X) as a polynomial identity.
    lhs = []
    for i,u in enumerate(Z):
        v = [0]*(8-i) + [u]
        for _ in range(i):
            v = mul(v,[1,0,1])
        lhs = add(lhs,v)
    assert lhs == M
    # (2*quartic) = G + sqrt(5)*H. Verify the norm and resolvent.
    G, H = [49,-13,-8,-3,2],[17,-1,-10,3]
    assert add(mul(G,G),neg(mul([5],mul(H,H)))) == mul([4],Z)
    # Arithmetic with h^2=5, represented as rational pairs.
    def times(u,v):
        a,b=u
        c,d=v
        return (a*c+5*b*d,a*d+b*c)
    def scale(k,u):
        return (k*u[0],k*u[1])
    def plus(*terms):
        return tuple(map(sum,zip(*terms)))
    p,q,r,s = [(F(G[i],2),F(H[i],2)) for i in (3,2,1,0)]
    R = (F(7),F(3))
    # (p²-4(q-R))*(R²-4s)=(pR-2r)².
    a = plus(times(p,p),scale(-4,q),scale(4,R))
    e = plus(times(R,R),scale(-4,s))
    m = plus(times(p,R),scale(-2,r))
    assert times(a,e) == times(m,m)

def check_order():
    b,c = A(B)/207, A(C)/207
    h = (1-c)**2-4*b
    def on(x,w):
        assert w**2 == 4*x**3 + h*x**2 - 2*(1-c)*b*x + b**2
    # P=(0,-b) after completing the square, W=2Y+(1-c)X-b.
    on(A(0),-b)
    invert(b.p)
    x,w = b,b*c
    on(x,w)
    # For 2 <= i <= 32, add P to iP. Each line has finite slope.
    for i in range(2,33):
        slope = (w+b)/x
        x = (slope**2-h)/4-x
        w = b-slope*x
        on(x,w)
    assert w == 0
    # Thus 33P is a finite point of order two, and no kP with
    # 1<=k<=33 is infinity. Every proper divisor of 66 is <= 33.
    return x

if __name__ == "__main__":
    check_parameter()
    choice = branch()
    print("Parameter norm and quadratic factorization verified.")
    print("Root in (-0.240411,-0.240410), 2e20 < discriminant < 3e20.")
    X = check_order()
    print("All chord identities and denominators verified, exact order 66.")
    val = eval_at(X.p,choice)
    print("Approximate abscissa of 33P (display only)",float((val.l+val.r)/2))
