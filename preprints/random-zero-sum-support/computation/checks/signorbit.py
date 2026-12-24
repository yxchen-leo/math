"""Exact certificates for the sign orbit, using only integer arithmetic."""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

M = ((6,55,106,153,208),
     (56,108,158,202,258),
     (105,151,207,257,308),
     (151,201,255,301,355),
     (201,252,306,352,404))


def trans(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cut(a, i, j):
    return tuple(tuple(a[u][v] for v in j) for u in i)


@lru_cache(None)
def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det(tuple(r[:i]+r[i+1:] for r in a[1:]))
               for i, x in enumerate(a[0]))


def adj(a):
    p = range(len(a))
    return tuple(tuple((-1)**(i+j)*det(cut(a, [l for l in p if l != j],
                                           [l for l in p if l != i]))
                       for j in p) for i in p)


def verify(a):
    n = len(a)
    assert n and all(len(r) == n for r in a)
    h = range(n)
    seen = {}
    for k in range(1,n+1):
        for i,j in product(combinations(h,k),repeat=2):
            b = cut(a,i,j)
            d = det(b)
            if not d:
                continue
            c = adj(b)
            for u in product((-1,1), repeat=k):
                # y = adj(B) u, v signs of J chosen to make the weights positive.
                y = tuple(dot(row,u) for row in c)
                if 0 in y:
                    continue
                v = tuple(1 if z*d > 0 else -1 for z in y)
                x = tuple(dot(col,v) for col in trans(c))
                if not all(w*z*d > 0 for w,z in zip(x,u)):
                    continue
                for s in product((-1,1),repeat=n):
                    if tuple(s[l] for l in i) != u:
                        continue
                    if not all(s[l]*dot([a[l][m] for m in j],y)*d < d*d for l in h if l not in i):
                        continue
                    for t in product((-1,1),repeat=n):
                        if tuple(t[m] for m in j) != v:
                            continue
                        if not all(t[m]*dot([a[l][m] for l in i],x)*d > d*d for m in h if m not in j):
                            continue
                        # Independently check the equilibrium on the full board.
                        r = tuple(s[l]*x[i.index(l)]*d if l in i else 0 for l in h)
                        q = tuple(t[m]*y[j.index(m)]*d if m in j else 0 for m in h)
                        mat = tuple(tuple(s[l]*t[m]*a[l][m] for m in h) for l in h)
                        assert det(cut(mat,i,j)) != 0 and min(*r,*q) >= 0
                        assert sum(r) == sum(q) > 0 and sum(z>0 for z in r) == sum(z>0 for z in q) == k
                        for l in h:
                            assert dot(mat[l],q) == d*d if l in i else dot(mat[l],q) < d*d
                        for m,col in enumerate(trans(mat)):
                            assert dot(col,r) == d*d if m in j else dot(col,r) > d*d
                        assert (s,t) not in seen
                        seen[s,t] = k
    return seen


if __name__ == '__main__':
    a = verify(M)
    b = {(t,tuple(-x for x in s)):k for (s,t),k in verify(trans(M)).items()}
    assert not (a.keys() & b.keys()) and len(a)+len(b) == 4**5
    freq = Counter((a | b).values())
    print(sorted(freq.items()))
    num = sum(k*c for k,c in freq.items())
    assert num == 2512 and num*2 < 5*4**5
    print(num,'/',4**5)
