"""Integer checks for the boundary formulas used at prime scales."""
from functools import cache
from math import comb
from roundtrip import down, parts, transpose
from pfaffian import power_sums


def boundary(lam):
    b = {part-i-1 for i, part in enumerate(lam)}
    return tuple(i for i in range(-len(lam), lam[0]+1)
                 if (i in b) != (i-1 in b or i == -len(lam)))


def enlarge(lam, m):
    return tuple(m*v for v in lam for _ in range(m))


def moment(x, j):
    return sum((-1)**i*u**j for i, u in enumerate(x))


def ramp(x, h):
    return sum((-1)**(i+j)*max(0, x[j]-x[i]-h)
               for j in range(len(x)) for i in range(j))


@cache
def free(c, j):
    # Exponential generating function exp(c*x + c*x^2/2).
    if j == 0:
        return 1
    if j == 1:
        return c
    return c * (free(c, j-1) + (j-1)*free(c, j-2))


def check(lam, high):
    x = boundary(lam)
    b = [v-u for u, v in zip(x,x[1:])]
    k = len(b)//2
    if len(b) != 2*k or down(lam)[1] != k:
        raise ArithmeticError(("corners",lam))
    l = min(b)
    counts = down(lam) + (0,0)
    if any(counts[j] != free(k,j) for j in range(l+1)):
        raise ArithmeticError(("free steps",lam))
    if free(k,l+1)-counts[l+1] != b.count(l):
        raise ArithmeticError(("first loss",lam))
    tr = transpose(lam)
    hooks = [row+tr[j]-i-j-1 for i,row in enumerate(lam)
             for j in range(row)]
    for h in range(1,x[-1]-x[0]+1):
        if hooks.count(h) != ramp(x,h):
            raise ArithmeticError(("hook profile",lam,h))
    p = power_sums(lam,high)
    for j in range(1,high+1):
        # Clear the powers of two in the boundary generating function.
        y = sum(comb(j,i)*p[j-i]*2**(j-i) for i in range(1,j,2))
        if y != 2**(j-1)*moment(x,j):
            raise ArithmeticError(("boundary transform",lam,j))
    for m in [2,3,5]:
        if boundary(enlarge(lam,m)) != tuple(m*a for a in x):
            raise ArithmeticError(("dilation",lam,m))


def coefficient(r):
    s = r+2
    k = r+s+2
    # Clear denominator 24 from the subleading reflection term.
    rhs = k*(48*r*s + 12*r*r + 48*r - (r+1)*(r*r+3*r+1)) + 2*s*(s-1)
    return rhs == 2*s*r*(-r*r+56*r+141)


if __name__ == "__main__":
    count = 0
    for n in range(1,23):
        for lam in parts(n):
            check(lam,12)
            count += 1
    # The difference is polynomial of degree at most 4. Five samples suffice.
    if not all(coefficient(j) for j in range(2,12,2)):
        raise ArithmeticError("reflection coefficient")
    print("First loss, ramps, moments, square dilation:",count,"nonempty shapes")
    print("Subleading coefficient identity: OK")
