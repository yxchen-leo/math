"""Exact verification of the 36 bulk identities and the two boundary strips.

The four variables denote nonnegative shifts of indices and the formal
parameter t. All loops are independent of the degree of the input problem.
"""
from math import factorial
from sparse import Poly, X, Y, Z, T


def bulk_case(m, s, p, region):
    k, r = m+s, m+2*s+2*T+2
    E = (m-1)*(m+2*s-5)
    N, L = 2*s*s*E, 6*s*s+E
    A, B = 2*(k*k+2*k+m+1), m*s*(m+2*s+3)
    if region == 'long':
        B *= (s+T)*(s+1+T)
    else:
        A *= (2*s+1)**2
        B *= s*(s+1)*(2*s+1+2*T)**2

    def w(u):
        return N+u*(u+2)*L

    def cross(u):
        return (r+u)*(r+u+1)*(m+u)*(m+u+1)

    def jump(u):
        H = (s-u)*(s+2*T+2-u)*(s+T+1-u)*(s+T-u)
        return H*(r+u)*(r+u+1)*(m-u)*(m+1-u)

    d = (2*(k+1)*(k+2*T+2)*((m+1)**2-p*p)*(r**2-p*p)
         - k*(k+2*T+3)*(cross(p)+cross(-p)))
    q = (B*w(p)*w(-p)*d
         - A*N*((p+1)*jump(p)*w(-p)+(1-p)*jump(-p)*w(p)))
    q = 4*q
    if region == 'last':
        q = q.exquo((T+s+p+1)*(2*T+2*s+1)*(2*T+s+p+2))
    if region == 'pre':
        q = q.exquo(T+s+p+1)
    return q.check(region)


def bulk():
    totals = [0, 0, 0, 0]
    for j in range(17):
        p = Poly(j) if j < 16 else 16+Z
        s = (16 if j < 16 else p)+Y
        totals[0] += bulk_case(s+1+X, s, p, 'long')
        m = (16 if j < 16 else p+1)+Y
        totals[1] += bulk_case(m, m+X, p, 'short')
    m = 16+Y
    totals[2] = bulk_case(m, m+1+X, m+1, 'last')
    totals[3] = bulk_case(m, m+X, m, 'pre')
    if totals != [17008,23430,430,839]:
        raise ArithmeticError(totals)
    return totals


def low(s, b):
    # k=64+X. The factorial and rising-factorial ratios are explicit tails.
    k, a = 64+X, 2*T+3
    def term(h, j):
        value = Poly(factorial(b)//factorial(j))
        for q in range(1+h-2*j,2):
            value *= k+q
        for end in (h,h+2*j):
            for q in range(-1,end):
                value *= a+k+q
        for lo, hi in ((j,b),(2*j,2*b)):
            for q in range(lo,hi):
                value *= a+2*q+1
        return value
    result = Poly()
    for j in range(s+1):
        result += ((k+1)*term(0,j)*term(0,s-j) - k*term(-1,j)*term(1,s-j))
    return result * (2**s)


def high(m, b, e):
    # k=2n+e. Here i denotes n-j. All range endpoints are fixed integers.
    n, a = 32+X, 2*T+3
    k = 2*n+e
    def term(h, i):
        f, g = (e+h)//2, (e+h+1)//2
        z = e+h+2*i
        if not 0 <= z <= 2*b+2:
            raise ArithmeticError('factorial tail')
        value = Poly(factorial(2*b+2)//factorial(z))
        for q in range(1-i,2):
            value *= n+q
        for q in range(g):
            value *= a+2*(n+q)
        for q in range(-b-1,g-i):
            value *= a+2*(2*n+q)
        for q in range(-i,f):
            value *= a+2*(n+q)+1
        for q in range(-2*i,f-i):
            value *= a+2*(2*n+q)+1
        return value
    result = Poly()
    for h in (0,-1):
        lo, hi = -((e+h)//2), m-e+(e-h)//2
        for i in range(lo,hi+1):
            result += (k+1 if h == 0 else -k)*term(h,i)*term(-h,m-e-i)
    return result * (2**(b-m))


def strips():
    a,b,c = [low(j,2) for j in range(3)]
    a.check('low constant')
    c.check('low quadratic')
    bad = sorted({j >> 24 for j,z in b.items() if z < 0})
    if bad != [0,1]:
        raise ArithmeticError(bad)
    for i in bad:
        (4*a.coeff(i)*c.coeff(i)-b.coeff(i)**2).check(('discriminant',i))
    bottom = sum(low(j,j).check(('low',j)) for j in range(3,16))
    top = []
    for e in (0,1):
        num = sum(high(j,j,e).check(('high',j,e)) for j in range(3,16))
        if e == 0:
            num += high(0,0,e).check('even endpoint')
        for i in ((1,) if e == 0 else (0,2)):
            b = i+1
            left, right = high(b,b,e), high(i,b,e)
            num += left.check(('leading',b,e))
            num += (left+right).check(('paired',b,e))
        top.append(num)
    if (bottom,top) != (27573,[11862,13419]):
        raise ArithmeticError((bottom,top))
    return dict(low=bottom,discriminants=bad,high=top)


if __name__ == '__main__':
    print('Bulk monomials', bulk(), flush=True)
    print('Boundary checks', strips(), flush=True)
