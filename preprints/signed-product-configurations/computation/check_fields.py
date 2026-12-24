"""Independent checks of the n=2 product-difference classification.

Python 3.10 or later. No third-party libraries. We construct all points
compatible with both (0,0) and (1,1) and solve the remaining clique
problem exactly. We never assume the four types in this search.
"""
from itertools import product
from math import isqrt

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))

def field(p, degree):
    assert prime(p) and degree in (1,2)
    # Identify a+bu with a+pb. For p odd take u^2=s where s is
    # nonsquare, and take u^2=u+1 at p=2.
    s = next((i for i in range(1,p) if pow(i,(p-1)//2,p)==p-1),1)
    e = int(p == 2)
    q = p**degree
    if degree==2:
        assert all((x*x-e*x-s)%p for x in range(p))
    def sub(x,y):
        return (x-y)%p+p*((x//p-y//p)%p)
    def mul(x,y):
        a,b,c,d=x%p,x//p,y%p,y//p
        return (a*c+b*d*s)%p+p*((a*d+b*c+b*d*e)%p)
    return range(q), sub, mul

def clique(points,adj):
    if not points:
        return ()
    # Split on the last vertex. Include it and restrict to its
    # neighbours, or exclude it. The larger branch wins.
    a=points[-1]
    b=points[:-1]
    first=(a,)+clique([x for x in b if adj(a,x)],adj)
    if len(first)>=len(b):
        return first
    return max(first,clique(b,adj),key=len)

def check(p,d):
    f,sub,mul=field(p,d)
    O,I=(0,0),(1,1)
    def adj(u,v):
        return mul(sub(u[0],v[0]),sub(u[1],v[1])) in (1,p-1)
    # For large extensions, preselect using the two possible norm
    # values by computing a multiplicative inverse.
    def power(x,k):
        if k == 0:
            return 1
        y=power(x,k//2)
        z=mul(y,y)
        return mul(z,x) if k%2 else z
    def neighbours():
        for x in f:
            if x in (0,1):
                continue
            inv=power(x,len(f)-2)
            assert mul(inv,x)==1
            for y in {inv,sub(0,inv)}:
                if adj((x,y),I):
                    yield (x,y)
    c=sorted(neighbours())
    if len(f) <= 121:
        assert c==[v for v in product(f, repeat=2) if adj(O,v) and adj(I,v)]
    witness=(O,I)+clique(c,adj)
    assert all(adj(x,y) for x in witness for y in witness if x!=y)
    assert len(witness)==len(set(witness))
    squares={mul(x,x) for x in f}
    if p==2:
        expect=4 if any(mul(x,x)==sub(x,1) for x in f) else 2
    elif p==3:
        expect=9 if p-1 in squares else 3
    elif p==5:
        expect=5
    else:
        expect=4 if 5 in squares else 3 if p-3 in squares else 2
    assert len(witness)==expect,(p,d,witness,expect)
    return len(c),len(witness)

if __name__=='__main__':
    print('characteristic,degree,order,other_candidates,maximum')
    for p in range(2,502):
        if prime(p):
            for d in ([1,2] if p<=101 else [1]):
                print(p,d,p**d,*check(p,d),sep=',')
