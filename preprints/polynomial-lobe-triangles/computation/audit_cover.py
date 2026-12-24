"""Independent arithmetic audit for the finite cover in mo-441947.lean.

Python 3.10+, standard library. The Lean kernel establishes the theorems.
This program unpacks the large numerals and checks the numerical inequalities
by a different arithmetic implementation. It does not parse general Lean or
replace the logical proof. Run with --show N to see one trial of block N.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import factorial, isqrt
from pathlib import Path
import argparse
import hashlib
import re
import sys

# Independent of the power-of-ten representation in the Lean development.
S = 1 << 152
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(10000)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def fmt(n, places=22):
    if n < 0:
        return "-" + fmt(-n, places)
    return f"{n//S}.{(n % S)*10**places//S:0{places}d}"


@dataclass(frozen=True, slots=True)
class I:
    lo: int
    hi: int

    def __repr__(self):
        return f"[{self.lo}/{S}, {self.hi}/{S}]"

    def __add__(self, b):
        if isinstance(b, int):
            return I(self.lo+b*S, self.hi+b*S)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, int):
            if b < 0:
                return -self * (-b)
            return I(self.lo*b, self.hi*b)
        values = [self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi]
        return I(min(values)//S, -((-max(values))//S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, int):
            require(b > 0, "nonpositive integer divisor")
            return I(self.lo//b, -((-self.hi)//b))
        return self * b.inv()

    def __rtruediv__(self, b):
        return self.inv() * b

    def inv(self):
        require(self.lo > 0, "denominator reaches zero")
        return I(S*S//self.hi, -((-S*S)//self.lo))

    def __pow__(self, k):
        require(k >= 0, "negative exponent")
        result = ONE
        for _ in range(k):
            result = result * self
        return result

    def sqrt(self):
        require(self.lo >= 0, "negative radicand")
        return I(isqrt(self.lo*S), isqrt(self.hi*S)+1)


ONE = I(S, S)
ZERO = I(0, 0)
UNIT = I(-1, 1)


def rat(a, b):
    return a*ONE/b


def pos(a):
    return a.lo > 0


def ok(a):
    return a.lo >= 0


def within(a, r):
    return max(abs(a.lo), abs(a.hi)) <= r.lo


@lru_cache(maxsize=32768)
def log_mantissa(n):
    # n/S in [1,2]. 2 atanh(t) through t^69 has error at most
    # 2*(1/3)^71 / (1-(1/3)^2). Work at a single dyadic endpoint.
    require(S <= n <= 2*S, "log mantissa out of range")
    t = rat(n-S, n+S)
    v = t*t
    ans = ZERO
    for j in range(69, 0, -2):
        ans = ans*v + ONE/j
    return 2*t*ans + 3*I(-S, S)/(3**71)


LOG2 = log_mantissa(2*S)


@lru_cache(maxsize=65536)
def ln_endpoint(n):
    require(n > 0, "log of nonpositive number")
    k = n.bit_length() - S.bit_length()
    if k < 0:
        return log_mantissa(n << -k) + k*LOG2
    lower = n >> k
    upper = -((-n) >> k)
    return I(log_mantissa(lower).lo, log_mantissa(upper).hi) + k*LOG2


def log(x):
    return I(ln_endpoint(x.lo).lo, ln_endpoint(x.hi).hi)


def exp_weights(d):
    # 49 terms suffice here. For |z| <= 2, the tail after degree 48
    # is bounded by twice the first omitted term.
    require(within(d, 2*ONE), "outside exponential range")
    w = [ONE]
    for k in range(1, 49):
        w.append(w[-1]*(-d)/k)
    return w


EXP_REM = (1 << 50)*I(-S, S)/factorial(49)


def bare():
    # Integrate monomials and x^n log(1+x) exactly up to the log 2 bound.
    v = [rat(1-(-1)**(n+1), n+1) for n in range(115)]
    u = [2*LOG2-2]
    for n in range(1, 115):
        u.append((2*LOG2-n*u[-1]-v[n])/(n+1))
    return v, u


BARE, LOG_BARE = bare()


def raw(w, j, basis=BARE):
    # |(1-x^2)x^j| and |(1-x^2)x^j log(1+x)| are at most 4.
    return sum(a*(basis[j+2*k]-basis[j+2*k+2]) for k, a in enumerate(w)) + 8*EXP_REM


def center(d):
    w = exp_weights(d)
    J = raw(w, 0)
    Z = raw(w, 2) / J
    t2 = 1-2*Z/(1-2*d*Z)
    f = (1-t2)*(sum(exp_weights(d*t2)) + EXP_REM)
    return f*(Z+t2)-Z, J, Z, t2.sqrt()


d0, d1 = (rat(i, 10**18) for i in (1880214935197889818, 1880214935197889819))
D = I(d0.lo, d1.hi)
require(pos(center(d0)[0]) and pos(-center(d1)[0]), "contact signs")
_, J, Z, T = center(D)
W = T+Z/T
rho = W/J
require(pos(rho-rat(895530951208,10**12)) and pos(rat(895530951210,10**12)-rho), "value")
WEIGHTS = exp_weights(D)
AM = [raw(WEIGHTS,j)/J if j%2 == 0 else ZERO for j in range(15)]
AL = [raw(WEIGHTS,j,LOG_BARE)/J for j in range(7)]
AM[0] = ONE
AM[2] = Z


def act(P, a):
    return [sum(u*v for u,v in zip(P, a[i:])) for i in range(len(a)-len(P)+1)]


def trial(P):
    m = act(P, act(P, AM))
    mlog = {s: act(P, act(P, [s**j*AL[j] for j in range(7)]))[0] for s in (1,-1)}
    cost = 2*act(P, AM)[0]-2*act(P,m)[0]/3-rat(4,3)
    for s in (1,-1):
        require(scan([s**k*a for k,a in enumerate(P)], ONE), "negative trial")
    return m, mlog, cost


def scan(row, a=ZERO):
    for x in row:
        a += x
        if not ok(a):
            return False
    return True


def divide(row, x):
    a = ZERO
    q = []
    for v in reversed(row):
        q.append(a)
        a = a*x+v
    return a, list(reversed(q))


def polynomial(code, row):
    # Prefix sums, then either a final scan or a double division.
    for _ in range(min(code//256, 2)):
        for j in range(1,len(row)):
            row[j] += row[j-1]
        require(ok(row[-1]), "negative terminal sum")
        code -= 256
    if code == 0:
        require(scan(row), "negative prefix sum")
        return
    z = rat(code-1,128)
    a, row = divide(row,z)
    b, row = divide(row,z)
    require(pos(a) and scan([4*a*v for v in row], -b*b), "quadratic bound")


def coefficients(m, mlog, nodes, y, s):
    (l,u),(r,v),(c,e) = nodes
    z = s*c
    def Q(f):
        return sum(w*f(s*x) for x,w in nodes)
    def F(x):
        return x**8*(1+3*x/2)/8/(1+3*x/4)**2
    def G(x):
        return x**9/9/(1+3*x/4)**2
    def diff(i):
        return (Q(lambda x: x**i)-s**i*m[i])/i
    a = Q(F)-m[8]/8
    b = mlog[s]+sum((-s)**j*m[j]/j for j in range(1,9))-Q(G)
    return [diff(2)+e*(y-c)*c, z*diff(2)-diff(3), diff(4)-z*diff(3),
            z*diff(4)-diff(5),diff(6)-z*diff(5),z*diff(6)-diff(7),
            a-z*diff(7), b+z*a, z*b]



def min_valid(margin, title):
    require(ok(margin), f"failed {title} with bound {fmt(margin.lo)}")
    minimum[title] = min(minimum.get(title,margin.lo), margin.lo)


def check_box(flags, z, P, l, r, weights, indices):
    i, j, side = flags
    s0, s1, t0, t1, y0, y1 = z
    require(pos(l-s1) and pos(r-l), "left node outside triangle")
    if side:
        require(ok(y0-r), "right node above y")
    else:
        require(pos(y0-l) and pos(r-y1) and pos(t0-r), "triangle interpolation")
    m, mlog, cost = trial(P)
    c = y0 if side else (y0+y1)/2
    require(all(within(x, ONE-I(1,1)) for x in (l,c,r)), "node outside (-1,1)")
    data = []
    for k,y in enumerate((y0,) if side else (y0,y1)):
        e = ZERO if side else weights[k]
        require(side or pos(e), "middle mass")
        u = (m[0]*r-m[1]-e*(r-y))/(r-l)
        v = m[0]-u-e
        data.append((u,v,e))
        nodes = [(l,u),(r,v),(c,e)]
        min_valid(u, "left mass")
        min_valid(v, "right mass")
        base = cost+D*m[2]
        for sign,root,idx in zip((1,-1),(i,j),indices[2*k:]):
            polynomial(idx, coefficients(m,mlog,nodes,y,sign))
            if root:
                base -= sum(w*log(1+sign*x) for x,w in nodes)+e*(y-c)*sign/(1+sign*c)
            else:
                base -= mlog[sign]
        if side:
            value = base+m[0]*log(2*W/(t1-s0))
            value += u*(log(l-s1)-log(y1-s1))+v*(log(r-s1)-log(y1-s1))
            min_valid(value, "side score")
        else:
            for a,b in product((s0,s1),(t0,t1)):
                value = base+m[0]*log(2*W/(b-a))
                value += u*(log(l-a)-log(c-a)-(y-c)/(c-a))
                value += v*(log(b-r)-log(b-c)+(y-c)/(b-c))
                min_valid(value, "corner score")
    if not side:
        (u,v,e),(U,V,E) = data
        min_valid(U*e-u*E, "left ratio")
        min_valid(v*E-V*e, "right ratio")


TABLE = (0,1,65,17,33,256,9,97,129,49,5,113,25,81,41,121)
T0 = rat(682653696697675, 10**15)


def unpack(n):
    position = 3
    def take(k):
        nonlocal position
        val = (n >> position) & ((1 << k)-1)
        position += k
        return val
    w,den,e = take(5),take(5),take(6)
    require(w >= 1, "invalid bit widths")
    a,b,c,d,l,r = (rat(take(w)-(1 << (w-1)),1 << den) for _ in range(6))
    weights = [rat(take(e),1 << e) for _ in range(2)]
    short = take(1)
    codes = [TABLE[take(4)] if short else take(10) for _ in range(4)]
    return ([1+a,4*b,4*c,6*d],l-T0,r+T0,weights,codes),position


def split(z,axis):
    k = 2*axis
    a,b = list(z),list(z)
    a[k+1] = b[k] = (z[k]+z[k+1])/2
    return a,b


def start(flags):
    i,j,side = flags
    h = rat(4,5)
    t = ONE if j else h
    return [-ONE if i else -h,-h,h,t,rat(3,5) if side else ZERO,t if side else rat(3,5)]


def sample_fmt(z):
    return " ".join(fmt((x.lo+x.hi)//2,15) for x in z)


def check_block(n, depth, z, flags, block, show):
    require(depth > 0,"depth limit")
    axis = n & 3
    if axis:
        a,b = split(z,axis-1)
        delta = (n >> 2) & 16383
        left = check_block(n >> 16, depth-1, a, flags, block, show)
        require(delta == left,"subtree length")
        right = check_block(n >> (16+delta), depth-1, b, flags, block, show)
        return 16+left+right
    if not (n & 4):
        i,j,_ = flags
        s,S1,t,t1,_,y1 = z
        eps = rat(1,1000)
        require(i and j and within(s+W,eps) and within(S1+W,eps)
                and within(t-W,eps) and within(t1-W,eps) and ok(2*eps-y1), "near region")
        counts['near'] += 1
        return 3
    info,length = unpack(n)
    if block in show:
        print(f"Block {block} sample, flags {flags}")
        print("s0 s1 t0 t1 y0 y1", sample_fmt(z))
        print("P coefficients", sample_fmt(info[0]))
        print("L R e0 e1", sample_fmt([*info[1:3], *info[3]]))
        print("polynomial codes", info[4])
        show.remove(block)
    check_box(flags,z,*info)
    counts[flags] += 1
    return length


PATTERN = re.compile(r"lemma block(\d+) : verify ((?:true|false) (?:true|false) (?:true|false)) (\d+) (\d+)"
                     r"\s+\(route \(start \2\) (\d+) (\d+)\) := by decide \+kernel")


def proof_data(source,show):
    blocks = PATTERN.findall(source)
    require([int(x[0]) for x in blocks] == list(range(143)),"missing or unordered blocks")
    sectors = {v:{} for v in product((False,True),repeat=3)}
    for block,text,depth,n,h,path in blocks:
        flags = tuple(x == "true" for x in text.split())
        path,h = int(path),int(h)
        require(path < 8**h,"wrong path length")
        steps = tuple((path >> (3*k)) & 7 for k in reversed(range(h)))
        require(steps not in sectors[flags],"duplicate path")
        sectors[flags][steps] = int(block),int(depth),int(n)

    def visit(trie,z):
        if () in trie:
            require(len(trie)==1,"overlapping outer leaves")
            block,depth,n = trie[()]
            try:
                length = check_block(n,depth,z,flags,block,show)
                require(n >> length == 0,"extra bits")
            except ArithmeticError as exc:
                raise ArithmeticError(f"block {block} {exc}") from exc
            return
        digits = {k[0] for k in trie}
        require(len(digits)==2 and min(digits) in (0,2,4) and max(digits)==min(digits)+1,
                "outer split does not cover parent")
        for key,child in zip(sorted(digits),split(z,min(digits)//2)):
            visit({p[1:]:v for p,v in trie.items() if p[0]==key},child)

    for flags,outer in sectors.items():
        visit(outer,start(flags))
        print(f"{flags}  {len(outer)} blocks, {counts[flags]} explicit trials",flush=True)
    require(counts['near']==69 and sum(counts.values())==3682,"unexpected leaf count")
    print("All 143 blocks and 3613 explicit trials passed, 69 leaves use the central bound.")



class Vec(tuple):
    """A vector or a quadratic form stored by its six coefficients."""

    def __add__(self, b):
        require(len(self)==len(b), "vector length")
        return Vec(x+y for x,y in zip(self,b))

    def __neg__(self):
        return Vec(-x for x in self)

    def __sub__(self,b):
        return self+(-b)

    def __mul__(self,k):
        return Vec(x*k for x in self)

    def __truediv__(self,k):
        return Vec(x/k for x in self)

    def dot(self,b):
        return sum(x*y for x,y in zip(self,b))


def cross(a, b):
    return Vec(a[j]*b[k] if j==k else a[j]*b[k]+a[k]*b[j]
               for j in range(3) for k in range(j,3))


def sq(a):
    return cross(a,a)


def test_form(H):
    a,b,c,d,e,f = H
    u = d-b*b/(4*a)
    v = e-b*c/(2*a)
    w = f-c*c/(4*a)
    for k,x in enumerate((a,u,w-v*v/(4*u))):
        require(pos(x), "quadratic form")
        min_valid(x, f"pivot {k+1}")


def top(x):
    return ONE/6+ONE/3/(1+x)


def bot(x):
    return ONE/(2+4*x/3)


X = Vec([ONE,ZERO,ZERO])
A = Vec([ZERO,ONE,ZERO])
Y = Vec([ZERO,ZERO,ONE])
DL = (X*(-6)+A*4+Y*2)/5
DR = (X*6+A*4+Y*2)/5
Q = [X*(-17*Z)/4, A/4+Y*5/2, X*17/4, A*23/4-Y*71/20]


def local(p):
    x,a,y = p
    L = -T + DL.dot(p)
    R = T + DR.dot(p)
    require(all(pos(v) for v in (L+W-a+x, y-L, R-y, W+a+x-R)), "local nodes")
    q = [v.dot(p) for v in Q]
    P = q[:]
    P[0] += 1
    m,mlog,_ = trial(P)
    q_mean = act(q,AM)

    def row(d,k):
        return sum((qj*(d*AM[k+j]+q_mean[k+j]) for j,qj in enumerate(Q)), X*0)

    B = [row(2,k) for k in range(4)]
    N = 1+B[0].dot(p)
    G = (B[3]-(DL+DR+Y)*(Z+B[2].dot(p))
         +B[1]*(L*R+(L+R)*y)-Y*(L*R*N))
    g = G.dot(p)
    rho0 = Z/(2*T**2)

    def weight(opposite, difference, gap):
        h = B[2]+G*(14*g)-B[1]*(opposite+y)+Y*(opposite*N)
        k = difference*(R-L)+(DR-DL)*T
        return (h-(k*N+B[0]*(2*T*T))*rho0)/(gap*(R-L))

    ul = weight(R,Y-DL,y-L)
    ur = weight(L,DR-Y,R-y)
    u = N*rho0+ul.dot(p)
    v = N*rho0+ur.dot(p)
    e = N-u-v
    nodes = [(L,u),(R,v),(y,e)]
    for t,r in nodes:
        require(pos(1-t) and pos(1+t) and pos(r),"local mass or node")
    for s in (1,-1):
        coef = coefficients(m,mlog,nodes,y,s)[2:]
        tilt = s*(ONE/3+14*g*(y/6-(L+R)/3))
        require(scan([28*w/(8**k) for k,w in enumerate(coef)],-(tilt**2))
                and scan(coef) and scan(coef,8*g*tilt),"local log remainder")

    def contact(F,H,B0,mass,delta):
        f,h,b = F.dot(p),H.dot(p),B0.dot(p)
        w = D+bot(-f/(1+T))/(1+T)**2+bot(f/(1-T))/(1-T)**2
        lin = H*(-T/W/(W-T))-B0/W
        form = (sq(F-H)*(-top((f-h)/(W-T))/(W-T)**2)
                +sq(B0-H)*(bot((b-h)/W)/W**2)+sq(F)*w)
        return cross(delta,lin)+form*mass

    cost = sum((cross(Q[k],row(3,k)) for k in range(4)),sq(X)*0)*(-2)/3
    test_form(cost-sq(G)*(14*D)+sq(X)*(N*bot(x/W)/W**2)+sq(Y)*(e*(1+D))
              +contact(DL,A-X,Y,u,ul)+contact(-DR,-A-X,-Y,v,ur))


def check_center():
    def cell(k):
        return I((k*S)//2000,-((-(k+1)*S)//2000))

    for i,j,k in product(range(-2,2),range(-2,2),range(4)):
        local(Vec(map(cell,(i,j,k))))
    print("All 64 central cells passed.")


minimum = {}
counts = Counter()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",nargs="?",type=Path,
                        default=Path(__file__).with_name('mo-441947.lean'))
    parser.add_argument("--show",action="append",type=int,default=[],metavar="N")
    args = parser.parse_args()
    data = args.file.read_bytes()
    print("SHA-256",hashlib.sha256(data).hexdigest())
    print("W/J lower",fmt(rho.lo))
    print("W/J upper",fmt(rho.hi+1+S//10**22))
    check_center()
    proof_data(data.decode("utf-8"),set(args.show))
    for k,v in sorted(minimum.items()):
        print(k,"lower bound",fmt(v))
    print("PASS")


if __name__ == "__main__":
    main()
