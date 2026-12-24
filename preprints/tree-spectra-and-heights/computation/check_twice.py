"""Independent group-algebra and geometric checks for loss <= 2*d*H."""
from itertools import permutations,product
from math import prod,gcd
from collections import Counter,defaultdict
import rectangular_dp as r


def check_group_ring():
    perms=list(permutations(range(4)))
    def chi22(s):
        fixed=sum(x==i for i,x in enumerate(s))
        if fixed==1:
            return -1
        if fixed==2:
            return 0
        return 2 if all(s[s[i]]==i for i in range(4)) else 0
    def chi21(s):
        return sum(x==i for i,x in enumerate(s[:3]))-1 if s[3]==3 else 0
    def conv(a,b):
        out=Counter()
        for s,t in product(perms,repeat=2):
            out[tuple(s[i] for i in t)]+=a(s)*b(t)
        return out
    for a,b,m,f in [(chi22,chi22,12,chi22),(chi21,chi21,3,chi21),
                    (chi22,chi21,3,chi22),(chi21,chi22,3,chi22)]:
        c=conv(a,b)
        assert all(c[x]==m*f(x) for x in perms)
    assert all(chi21(x)==chi22(x) for x in perms if x[3]==3)
    print("PASS 4 group-ring identities on all 24 permutations, including (2,2) restricted to (2,1)")


def project_orders():
    W=[(1,0,0),(0,1,0),(0,0,1)]
    G=[(0,0,0)]
    h=(1,1,1)
    def tri_tests(base,extra):
        result={}
        for probes in product([r.pair_a,r.pair_b],repeat=3):
            bydegree=Counter()
            for v in product(base+[extra],repeat=4):
                index=[sum(b<<i for i,b in enumerate(u)) for u in zip(*v)]
                bydegree[v.count(extra)]+=prod(p[j] for p,j in zip(probes,index))
            result[probes]=dict((d,a) for d,a in bydegree.items() if a)
        return result
    for gen,expected in [(W,1),(G,2)]:
        polys=tri_tests(gen,h)
        assert set(d for p in polys.values() for d in p)=={expected}
        assert any(abs(z)>0 for p in polys.values() for z in p.values())
    # 3 times the (2,1) projector on three copies equals 2 id-(123)-(132).
    def tri(W):
        res=defaultdict(int)
        for words in product(W,repeat=3):
            for shifts in product(range(3),repeat=3):
                rows=tuple(x[t:]+x[:t] for x,t in zip(zip(*words),shifts))
                res[rows]+=prod(2 if t==0 else -1 for t in shifts)
        return sum(a*a for a in res.values())
    assert tri(W)>0 and tri(G)==0
    print("PASS 16 rectangular tests of W+t*111 and 000+t*111, orders 1 and 2, residual three-copy projections")


def roots():
    # Include infinity among the 2d roots. Transform every factor by
    # a fixed matrix with determinant 1, then compute actual cut minors.
    n=4
    cuts=[(0,),(1,),(2,),(3,),(0,1)]
    words=list(product((0,1),repeat=n))
    U=[(j+1,1) for j in range(n)]
    V=[(j+2,1) for j in range(n)]
    P=[prod(U[i][b] for i,b in enumerate(x)) for x in words]
    Q=[prod(V[i][b] for i,b in enumerate(x)) for x in words]
    def minors(z,S):
        rows=defaultdict(dict)
        for w,a in zip(words,z):
            rows[tuple(w[i] for i in S)][tuple(w[i] for i in range(n) if i not in S)]=a
        return [u[x]*v[y]-u[y]*v[x] for u in rows.values() for v in rows.values()
                for x in u for y in u]
    template=[minors([a+b for a,b in zip(P,Q)],S) for S in cuts]
    assert all(any(v) for v in template)
    count=drops=0
    for d in range(1,13):
        special={(i,1) for i in range(1,2*d)}|{(1,0)}
        for x,y in sorted(special|{(-1,1),(0,1),(2*d,1)}):
            A=y*prod(x-j*y for j in range(1,d))
            B=prod(x-j*y for j in range(d,2*d))
            T=[A*a+B*b for a,b in zip(P,Q)]
            assert any(T) and (A*B==0)==((x,y) in special)
            drops+=int(A*B==0)
            for S,w in zip(cuts,template):
                assert minors(T,S)==[A*B*a for a in w]
                count+=1
    print(f"PASS {drops} prescribed rank drops in degrees 1..12, including infinity; {count} full minor-vector checks")


def factors(n):
    p=2
    out=Counter()
    while p*p<=n:
        while n%p==0:
            n//=p
            out[p]+=1
        p+=1
    if n>1:
        out[n]+=1
    return out


def arithmetic():
    count=0
    for x in range(1,71):
        for y in range(1,71):
            if gcd(x,y)!=1:
                continue
            a=factors(x)
            b=factors(y)
            assert a+b==factors(x*y)
            assert all(a[p]==0 or b[p]==0 for p in a.keys()|b.keys())
            # The reference GHZ family has discriminant x^2 y^2.
            assert sum((a,b,a,b),Counter())==factors((x*y)**2)
            assert 2*x*y<=x*x+y*y
            count+=1
    for j in range(1,41):
        x=2**j
        y=x+1
        assert 1<=x*y and x*y<=x*x+y*y<=3*x*y
    print(f"PASS {count} primitive inputs, prime exponents; 40 pairs testing quadratic growth of contact products")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    check_group_ring()
    project_orders()
    roots()
    arithmetic()
