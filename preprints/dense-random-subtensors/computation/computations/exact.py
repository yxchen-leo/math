"""Exhaustive finite checks of identities in the proof, with exact arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from collections import Counter
from json import dumps

def matchings(vertices):
    if not vertices:
        yield ()
        return
    x, *others = vertices
    for i, y in enumerate(others):
        for tail in matchings(others[:i]+others[i+1:]):
            yield ((x, y),) + tail

def all_pairs(n):
    for skip in (range(n) if n%2 else (None,)):
        yield from matchings([i for i in range(n) if i != skip])

def matching_identity():
    """Matrix coefficients of E sum_(i,j) (c_i-c_j)(b_i-b_j)."""
    count = 0
    for n in range(1, 11):
        q = F(n-1,n) if n%2 == 0 else F(1)
        C = Counter()
        size = 0
        for pairs in all_pairs(n):
            assert len(set(i for a in pairs for i in a)) == 2*len(pairs)
            size += 1
            for i,j in pairs:
                C[i,i] += 1
                C[j,j] += 1
                C[i,j] -= 1
                C[j,i] -= 1
        for i,j in product(range(n), repeat=2):
            assert q*C[i,j]/size == (i==j)-F(1,n)
        count += size
    return count

def local_cost():
    # Endpoints suffice for the maximum squared change, by convexity in each entry.
    tests = 0
    for scale in (1,2):
        for c,d,x,y in product(range(-scale,scale+1),repeat=4):
            for a,b,h,k in product(range(2),repeat=4):
                D = ((c-d)*(a-b)-(x-y)*(h-k))**2
                changes = (c!=x)+(d!=y)+(a!=h)+(b!=k)
                assert D <= 16*scale**2*changes
                tests += 1
    return tests

def metrics():
    tests = 0
    for d, N in ((2,12),(3,8),(4,5),(5,4)):
        for n in range(1,N+1):
            choices = [(k,j) for k in range(1,n+1) for j in range(max(0,2*k-n),k+1)]
            for row in product(choices,repeat=d):
                ks,js=zip(*row)
                gap = prod(ks)-prod(js)
                assert prod(ks)*sum(k-j for k,j in row) <= sum(ks)*gap
                if len(set(ks))==1:
                    k=ks[0]
                    distance=sum(k-j for j in js)
                    assert k**(d-1)*distance <= d*gap
                    assert gap <= k**(d-1)*distance
                    assert (2*k-d*(n-k))*k**(d-1)*distance <= 2*k*gap
                tests += 1
    return tests

def quotas():
    """All attainable floor pairs (floor(n*a),floor(L*a)), 0<a<1."""
    tests = 0
    for n in range(2,33):
        for L in range(1,n+1):
            m,r=divmod(n,L)
            for k in range(1,n):
                for b in range((L*k)//n, (L*(k+1)-1)//n+1):
                    assert 0<=k-m*b<=m+L
                    mass=comb(n,L)
                    W=[comb(k,i)*comb(n-k,L-i) for i in range(L+1)]
                    assert sum(W)==mass
                    x=F(L*k,n)
                    assert abs(x-b)<2 and sum(i*w for i,w in enumerate(W))==x*mass
                    var=sum((i*n-L*k)**2*w for i,w in enumerate(W))
                    assert var==F(L*k*(n-k)*(n-L),n-1)*mass
                    removed=F(m*sum(max(i-b,0)*w for i,w in enumerate(W)),mass)+F(k*r,n)
                    added=F(m*sum(max(b-i,0)*w for i,w in enumerate(W)),mass)
                    u,v=1-removed/k,added/(n-k)
                    assert u*k+v*(n-k)==m*b
                    assert 0<=u<=1 and 0<=v<=1
                    assert 1-u*u+2*u*v+v*v<=4*(1-u+v)
                    assert (1-u+v)*min(k,n-k)<=removed+added
                    assert max(0,removed+added-L-2*m)**2<=L*m*m
                    tests+=1
    return tests

def covariance():
    # Compare the raw coefficient inner product to the overlap polynomial
    # for all pairs of legal spins on two sites with L=2, b=1.
    tests=0
    for d in (2,3):
        states = list(product(range(2),repeat=2*d))
        configs=[]
        for spin in states:
            axes=[{2*i+spin[2*j+i] for i in range(2)} for j in range(d)]
            configs.append((axes,set(product(*axes))))
        for (axes,box),(other,box2) in product(configs,repeat=2):
            traces=[F(len(x&y),2) for x,y in zip(axes,other)]
            assert F(len(box & box2),4**(d-1))==F(2,2**(d-1))*prod(traces)
            tests+=1
    return tests

if __name__=="__main__":
    assert __debug__, "Keep assertions enabled"
    print(dumps({f.__name__:f() for f in (matching_identity,local_cost,metrics,quotas,covariance)},sort_keys=True))
