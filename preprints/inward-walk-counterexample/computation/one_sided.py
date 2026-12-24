"""Exact rational upper bound disproving an auxiliary inequality, not MO236296."""
from fractions import Fraction as F
from collections import defaultdict

n, K, m = 14, 180, 4
U = ((-5, 4), (8, 9))
V = ((-32, 1), (5, 36))


def denominator(Y):
    return sum(w for _, w in Y)


def step(x):
    return U if x >= 0 else V


def sign(x):
    return -1 if x >= 0 else 1


def evolve(d, Y):
    out = defaultdict(int)
    for x, count in d.items():
        for y, w in Y:
            out[max(x-y, 0)] += w*count
    return out


def drawdowns(Y):
    d = {0: 1}
    mass = 1
    means = [F(0)]
    for i in range(1, K+1):
        d = evolve(d, Y)
        mass *= denominator(Y)
        assert sum(d.values()) == mass
        if i <= n:
            means.append(F(sum(x*w for x, w in d.items()), mass))
    return d, mass, means


def dp():
    # p_i(x) is constant on [x,x+1) for integral x.
    f = {x: F(int(x >= 0)) for x in range(-5*n, 8*n)}
    p0 = [f[0]]
    for i in range(1, n+1):
        def prev(x):
            return f.get(x, F(int(x >= 0)))
        f = {x: sum(prev(x+sign(x)*y)*w for y,w in step(x))/denominator(step(x))
             for x in range(-5*n, 8*n)}
        p0.append(f[0])
    prefix = [F(0)]
    for j in range(8*n):
        prefix.append(prefix[-1]+f[j])
    def g(j):
        return prefix[j] if j <= 8*n else prefix[-1]+j-8*n
    return p0, g


def check():
    for Y in U, V:
        assert sum(y*w for y,w in Y)==m*denominator(Y)
        assert sum(y*y*w for y,w in Y)==52*denominator(Y)
    du, su, e = drawdowns(U)
    dv, sv, _ = drawdowns(V)
    p0, g = dp()
    rhs = sum((e[i]-e[i-1])*p0[n-i] for i in range(1,n+1))
    t = F(21,20)
    z = sum(w*t**(-y) for y,w in U)/denominator(U)
    assert z < 1
    eps = z**(K+1)/(1-z)/(t-1)
    num = F(0)
    for j in range(5):
        count = 36*sum(dv.get(x,0) for x in range(5-j))
        num += count*sum(c*(g(d+j)+g(d+j+1))/2 for d,c in du.items())
    upper = num/(su*sv*37*m)+eps
    assert eps < F(1,10**8)
    assert upper < F(199,100) < 2 < rhs
    print("PASS. Only the proposed auxiliary estimate is false.")
    print("LHS < 199/100 < 2 < RHS   (proved by rational arithmetic)")
    print("Rounded upper bound, RHS, tail:",float(upper),float(rhs),float(eps))


if __name__ == "__main__":
    check()
