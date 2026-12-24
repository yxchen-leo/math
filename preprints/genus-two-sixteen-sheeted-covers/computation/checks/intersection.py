"""Exact arithmetic check for the intersection number in the genus-two note.

No external packages.  Run with Python 3.10 or later.  This checks the
coefficient calculation, not the geometric hypotheses or transversality.
"""
from fractions import Fraction as F
from math import comb, factorial

# Formal variables are x, h, theta. Complex codimension is total degree.
# Terms above the individual or total bounds integrate to zero.
def keep(key):
    return sum(key) <= 9 and all(0 <= a <= b for a, b in zip(key, (5, 6, 2)))

def mon(key=(0, 0, 0), c=1):
    return {key: F(c)} if keep(key) and c else {}

def add(*polys):
    result = {}
    for p in polys:
        for m, c in p.items():
            result[m] = result.get(m, F(0)) + c
    return {m:c for m,c in result.items() if c}

def scale(p, c):
    return {m: a*c for m,a in p.items() if a*c}

def mul(p, q):
    result = {}
    for A, a in p.items():
        for B, b in q.items():
            m = tuple(u + v for u,v in zip(A, B))
            if keep(m):
                result[m] = result.get(m, F(0)) + a*b
    return {m:c for m,c in result.items() if c}

def power(p, n):
    ans = mon()
    for _ in range(n):
        ans = mul(ans, p)
    return ans

x, h, theta = (mon(k) for k in [(1,0,0),(0,1,0),(0,0,1)])

def newton(e):
    """Compute c_(9-e) from the power sums of the virtual Chern roots.

    e = 0 for the full compactification, 1 for the subsystem s(p) = 0.
    """
    data = [(1, 23-2*e, 4, scale(h,4)),
            (-1, 15-e, 3, add(scale(h,4),scale(x,-1))),
            (1, 1, 0, add(scale(h,4),scale(x,-4)))]
    if sum(s*r for s,r,_,_ in data) != 9-e:
        raise ArithmeticError("rank")
    sums = {}
    c = [mon()]
    for k in range(1,10-e):
        # ch(E)=(r-m^2 theta) exp(t). Multiply the degree-k part by k!.
        sums[k] = add(*(add(scale(power(t,k),s*r),
                        scale(mul(theta,power(t,k-1)), -s*m*m*k))
                        for s,r,m,t in data))
        c.append(scale(add(*(scale(mul(c[k-j],sums[j]), (-1)**(j-1))
                             for j in range(1,k+1))), F(1,k)))
    return c[-1]

def binomial(e,i,j,k):
    """Direct extraction from the factored total Chern class."""
    a, b = 3+i, 4-e+j
    return 4**b * sum(F((-16)**(k-t)*9**t,
                        factorial(k-t)*factorial(t)) *
                      (comb(14-e+t+a,a) - 4*comb(13-e+t+a,a-1))
                      for t in range(k+1))

def integration(e):
    c = newton(e)
    total = F(0)
    print("Subsystem index",e)
    print("x  h  theta     coefficient    contribution")
    for i in range(3):
        for j in range(3-i):
            k = 2-i-j
            key = (3+i,4-e+j,k)
            a = c.get(key, F(0))
            b = binomial(e,i,j,k)
            if a != b:
                raise ArithmeticError((key,a,b))
            weight = F(2, factorial(i)*factorial(j))
            total += a*weight
            print(*key, str(a).rjust(17), str(a*weight).rjust(15))
    print("Top Chern number", total)
    return total

def residue():
    # With s(z)=u + v*z+... and the local normalization e^4=dz/z^2,
    # expand (u+v*z)^4.  Only degree 1 in z produces the residue.
    # x stands for u and h for v here.
    terms = power(add(x, h), 4)
    linear = {a:b for a,b in terms.items() if a[1]==1}
    if linear != {(3,1,0):F(4)}:
        raise ArithmeticError(linear)
    return next(iter(linear))[0]

if __name__ == "__main__":
    full, subsystem = integration(0), integration(1)
    factor = residue()
    net = full - factor * subsystem
    if (full,subsystem,factor,net) != (309504,51200,3,155904):
        raise ArithmeticError((full,subsystem,factor,net))
    print("Generic length per fourth root",net)
    print("All fourth roots", 4**4 * net)
