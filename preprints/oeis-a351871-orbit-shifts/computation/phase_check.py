"""Exact arithmetic-column test for A351871. Python 3.9+ and no packages.

python -B phase_check.py 27 60 0 3
python -B phase_check.py --check
The four integers are x, y, N (starting at zero) and p. Arithmetic
columns and a periodic choice of complementary factors are equivalent
on positive mixed orbits. On odd orbits this checks just the columns.
"""
import argparse
from math import gcd


def out(x, y):
    g = gcd(x, y)
    return g + (x+y)//g


def supported(n, d):
    """Test rad(n) | d by modular exponentiation, for n>0."""
    if n <= 0 or d < 0:
        raise ValueError("supported needs n>0 and d>=0")
    return pow(d, n.bit_length(), n) == 0


def slice_ok(x, y, u, v, w):
    """Exactly when out(x+ku,y+kv)=out(x,y)+kw for every natural k."""
    g = gcd(x, y)
    X, Y = x//g, y//g
    if u*y == v*x:
        return (u, v) == (X*w, Y*w)
    d = gcd(u, v)
    if g*w != u+v or d % g:
        return False
    a, b = u//d, v//d
    return supported(abs(a*Y-b*X), d//g)


def slow_slice(x, y, u, v, w):
    """Independent bounded version of Rows.probe."""
    g = gcd(x, y)
    r = abs(x*v-y*u)
    if not r:
        return u == (x//g)*w and v == (y//g)*w
    return g*w == u+v and all(gcd(x+k*u, y+k*v) == g for k in range(r+2))


def test(x, y, N, p, probe=slice_ok):
    if min(x, y, p) <= 0 or N < 0:
        raise ValueError("x,y,p must be positive and N nonnegative")
    for _ in range(N):
        x, y = y, out(x, y)
    a = [x, y]
    for _ in range(2*p):
        a.append(out(a[-2], a[-1]))
    v = [a[j+p]-a[j] for j in range(p+2)]
    if min(v) < 0 or v[:2] != v[p:]:
        return None
    for j in range(p):
        if not probe(a[j], a[j+1], *v[j:j+3]):
            return None
    g = [gcd(a[j], a[j+1]) for j in range(p)]
    e = [(a[j]+a[j+1])//g[j] if v[j]*a[j+1] == v[j+1]*a[j] else g[j]
         for j in range(p)]
    return {"arithmetic": True, "periodic": not any(v), "step": v[:p],
            "content": gcd(*v[:2]), "selected_factors": e}


def check():
    from itertools import product
    n = hits = 0
    for x, y in product(range(1, 22), repeat=2):
        for u, v in product(range(16), repeat=2):
            for w in {(u+v)//gcd(x,y), 0, u*gcd(x,y)//x}:
                r = slice_ok(x, y, u, v, w)
                if r != slow_slice(x, y, u, v, w):
                    raise ArithmeticError((x, y, u, v, w))
                n += 1
                hits += int(r)
    print("local tests", n, "accepted", hits)
    n = hits = 0
    for x, y, N, p in product(range(1, 18), range(1, 18), range(3), range(1, 8)):
        r = test(x, y, N, p)
        if r != test(x, y, N, p, slow_slice):
            raise ArithmeticError((x, y, N, p))
        n += 1
        hits += int(r is not None)
    for x, y in ((27,60),(60,32),(32,27),(864,27)):
        for N, p in product(range(3), range(1, 10)):
            r = test(x, y, N, p)
            if r != test(x, y, N, p, slow_slice) or (r is not None) != (
                    p % 3 == 0 and (x != 864 or N > 0)):
                raise ArithmeticError((x, y, N, p))
            n += 1
            hits += int(r is not None)
    print("column tests", n, "accepted", hits)
    if test(27,60,0,3) is None or test(27,60,0,1) is not None:
        raise ArithmeticError("Lean examples disagree")
    print("Lean examples OK")
    print(test(27,60,0,3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("args", type=int, nargs="*")
    opt = parser.parse_args()
    if opt.check:
        check()
    elif len(opt.args) == 4:
        print(test(*opt.args) or {"arithmetic": False})
    else:
        parser.error("Use --check or give x y N p")
