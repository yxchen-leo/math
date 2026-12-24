"""Residual arithmetic and one finite rank witness. Python >=3.9, no packages."""
from hashlib import shake_256

def residual():
    for a in range(3, 80):
        for k in range(a+3, a+16):
            for e in range(1, k-a-1):
                r = (2*a-3)*k + 2*e
                for s in range(r//(a+1)+1, r//a+1):
                    u = r-a*s
                    delta = k*u-s*e
                    if (u*(k-e) > r and 0 < delta <= r
                            and a*(s-u) < s and (2*a-1)*e < 4*(k-e)):
                        yield a, k, e, s, u, r, (a-1)*k+e, r-s, delta

p = 1009
def unit(n, j):
    return [int(i == j) for i in range(n)]

def product(x, y):
    return [a*b % p for a in x for b in y]

def echelon(rows):
    piv = {}
    for row in rows:
        v = row[:]
        for j, b in piv.items():
            if v[j]:
                v = [(x-v[j]*y) % p for x, y in zip(v, b)]
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            z = pow(v[j], -1, p)
            piv[j] = [z*x % p for x in v]
    return piv

def kernel(rows):
    n = len(rows[0])
    B = echelon(rows)
    for j in range(n):
        if j not in B:
            v = unit(n, j)
            for i, b in reversed(list(B.items())):
                v[i] = -sum(x*y for x, y in zip(v, b)) % p
            if any(sum(x*y for x, y in zip(v, row)) % p for row in rows):
                raise ArithmeticError('incorrect kernel vector')
            yield v

def witness():
    b, r, h, w, s = 43, 76, 9, 53, 13
    data = shake_256(b'path/43/63/0').digest(2*r*(3+b))
    it = iter(data)
    def draw(n):
        return [(next(it) + 256*next(it)) % p for _ in range(n)]
    X = [draw(3) for _ in range(r)]
    Y = [draw(b) for _ in range(r)]
    base = [product(x,y) for x,y in zip(X,Y)]
    if len(echelon(base)) != r:
        raise ArithmeticError('base evaluation rank')
    rows = []
    for i, (x,y) in enumerate(zip(X,Y)):
        eq = base + [product(x, unit(b,j)) for j in range(b)]
        eq += [product(unit(3,j), y) for j in range(3)]
        L = list(kernel(eq))
        if len(L) != h:
            raise ArithmeticError('incorrect dimension')
        u = [int(g*w < (i+1)*h and i*h < (g+1)*w) for g in range(s)]
        rows.extend(product(u, v[:w]) for v in L)
    return len(rows), len(rows[0]), len(echelon(rows))

if __name__ == '__main__':
    exc, test = list(residual()), witness()
    print('a,k,e,s,u,r,b,c,delta =', exc)
    print('rows, columns, rank =', test)
    if exc != [(5, 10, 3, 13, 11, 76, 43, 63, 71)] or test != (684,689,684):
        raise ArithmeticError('check failed')
