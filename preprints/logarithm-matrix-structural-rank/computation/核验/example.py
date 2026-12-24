"""Exact rational example for a 5-by-5 logarithm matrix. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod, gcd, lcm


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def transpose(a):
    return list(zip(*a))


def dot(v,w):
    return sum(x*y for x,y in zip(v,w,strict=True))


def matmul(a,b):
    return [[dot(row,col) for col in transpose(b)] for row in a]


def det(a):
    n = len(a)
    def sign(p):
        return (-1) ** sum(p[i] > p[j] for i,j in combinations(range(n),2))
    return sum(sign(p) * prod(a[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))


def kernel(a):
    """A basis over Q, displayed as primitive integer vectors."""
    b = [list(map(Q,row)) for row in a]
    n = len(b[0])
    pivots = []
    for j in range(n):
        r = len(pivots)
        k = next((k for k in range(r,len(b)) if b[k][j]), None)
        if k is None:
            continue
        pivots.append(j)
        b[k],b[r] = b[r],b[k]
        b[r] = [x/b[r][j] for x in b[r]]
        for i in range(len(b)):
            if i != r:
                b[i] = [x-b[i][j]*y for x,y in zip(b[i],b[r],strict=True)]
    result = []
    for j in range(n):
        if j in pivots:
            continue
        v = [Q(0)]*n
        v[j] = Q(1)
        for k,i in enumerate(pivots):
            v[i] = -b[k][j]
        denom = lcm(*(x.denominator for x in v))
        v = [int(x*denom) for x in v]
        g = gcd(*v)
        v = [x//g for x in v]
        check(all(dot(row,v)==0 for row in a) and any(v),'kernel vector')
        result.append(v)
    return result


I = range(5)
positions = [(i,j) for i,j in product(I,I) if i==0 or j<2]
L = [[(i+1)**j for j in I] for i in I]
R = [[(j+2)**i for j in I] for i in I]
check(det(L)*det(R)!=0,'invertible changes')
# A(t) = L T(t) R, with 13 independent parameters in the first row
# and first two columns of T(t). The rank of every T(t) is at most 3.
B = [[[L[i][a]*R[b][j] for j in I] for i in I] for a,b in positions]
u = list(range(1,14))
A = [[sum(c*e[i][j] for c,e in zip(u,B,strict=True)) for j in I] for i in I]
W,V = kernel(transpose(A)), kernel(A)
check(len(W)==len(V)==2,'rank must be three')
check(len(kernel(W))==len(kernel(V))==3,'independent basis vectors')
check(not kernel([row for e in B for row in e]),'common right kernel')
check(not kernel([row for e in B for row in transpose(e)]),'common left kernel')
print('Coefficients in row-major order',positions)
print('u =',u)
print('A(u) =')
for row in A:
    print(row)
print('W basis',W)
print('V basis',V)
entries = 0
for e,w,v in product(B,W,V):
    check(dot(w,[dot(row,v) for row in e]) == 0,'nonzero coefficient')
    entries += 1
print('Zero bilinear coefficients',entries,'out of',4*len(B))
print('Common left and right kernel dimensions',0,0)
counts = []
for size in range(1,6):
    subs = list(combinations(I,size))
    nz = sum(det([[A[i][j] for j in cols] for i in rows]) != 0
             for rows,cols in product(subs,repeat=2))
    counts.append((nz,len(subs)**2))
print('Nonzero / all ordinary minors by size',counts)
check(counts==[(25,25),(100,100),(100,100),(0,25),(0,1)],'minor counts')
print('All exact arithmetic checks passed.')
