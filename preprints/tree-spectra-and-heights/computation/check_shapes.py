"""Exact tests for joint Schur shapes and the arithmetic inequality. Python 3.10+.

Vectors are stored on orbits of the simultaneous permutation of n copies.
A coefficient in this encoding is a SUM over an orbit. A central character
sum maps invariant vectors to invariant vectors. This permits using any
representative for each input orbit. No floating point in any test here.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod
from random import Random

# S_n character tables by cycle type. Partitions encoded in decreasing order.
# The leading entry of each row is the degree.
TABLE = {
    2: ([(1,1),(2,)], {(2,): (1,1), (1,1): (1,-1)}),
    3: ([(1,1,1),(2,1),(3,)],
        {(3,):(1,1,1), (2,1):(2,0,-1), (1,1,1):(1,-1,1)}),
    4: ([(1,1,1,1),(2,1,1),(2,2),(3,1),(4,)],
        {(4,):(1,1,1,1,1), (3,1):(3,1,-1,0,-1), (2,2):(2,0,2,-1,0),
         (2,1,1):(3,-1,-1,0,1), (1,1,1,1):(1,-1,1,1,-1)}),
}


def cycle_type(p):
    seen = set()
    out = []
    for j in range(len(p)):
        if j in seen:
            continue
        k = 0
        while j not in seen:
            seen.add(j)
            j = p[j]
            k += 1
        out.append(k)
    return tuple(sorted(out, reverse=True))


@lru_cache(None)
def group(n):
    types, chars = TABLE[n]
    data = tuple((p, types.index(cycle_type(p))) for p in permutations(range(n)))
    for a, x in chars.items():
        for b, y in chars.items():
            assert sum(x[j]*y[j] for p, j in data) == factorial(n)*(a == b)
    return data


def tensor_power(t, n):
    nz = [i for i, a in enumerate(t) if a]
    v = {}
    for w in combinations_with_replacement(nz, n):
        orbit = factorial(n) // prod(factorial(z) for z in Counter(w).values())
        v[w] = orbit * prod(t[j] for j in w)
    return v


@lru_cache(50000)
def kernel(mask, w):
    """All joint-orbit transitions for one cut, grouped by output and shape."""
    n = len(w)
    chars = TABLE[n][1]
    counts = defaultdict(lambda: [0]*len(chars))
    left = tuple(x & mask for x in w)
    right = tuple(x ^ a for x, a in zip(w, left))
    for p, j in group(n):
        z = tuple(sorted(right[i] | left[p[i]] for i in range(n)))
        counts[z][j] += 1
    output = []
    for lam, chi in chars.items():
        row = []
        for z, d in counts.items():
            c = chi[0]*sum(x*y for x, y in zip(d, chi))
            if c:
                row.append((z, c))
        output.append((lam, tuple(row)))
    return tuple(output)


def split(v, mask, bound, check=False):
    """Multiply all projectors by n! so outputs are integral."""
    out = defaultdict(lambda: defaultdict(int))
    for w, c in v.items():
        for lam, row in kernel(mask, w):
            if len(lam) <= bound:
                a = out[lam]
                for z, x in row:
                    a[z] += x*c
    out = {lam:{w:x for w, x in y.items() if x} for lam, y in out.items()}
    out = {lam:y for lam, y in out.items() if y}
    if check:
        n = len(next(iter(v)))
        added = Counter()
        for y in out.values():
            added.update(y)
        assert added == Counter({w:factorial(n)*x for w,x in v.items()})
    return out


def joint(t, masks, n, ranks, check=False):
    def rec(j, labels, v):
        if j == len(masks):
            yield labels, v
            return
        for lam, y in split(v, masks[j], ranks[j], check).items():
            yield from rec(j+1, labels+(lam,), y)
    yield from rec(0, (), tensor_power(t, n))


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return sum((1-2*(i % 2))*x*det([row[:i]+row[i+1:] for row in a[1:]])
               for i,x in enumerate(a[0]) if x)


def submatrix(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def flatten(t, mask):
    # Least significant bit = first site. Only qubits are used in this file.
    other = (len(t)-1)^mask
    left = [i for i in range(len(t)) if not (i & other)]
    right = [i for i in range(len(t)) if not (i & mask)]
    if len(left) > len(right):
        left, right = right, left
    return [[t[i|j] for j in right] for i in left]


def factors(z):
    result = {}
    j = 2
    while j*j <= z:
        while z % j == 0:
            z //= j
            result[j] = result.get(j, 0)+1
        j += 1
    if z > 1:
        result[z] = 1
    return result


def matrix_data(a):
    # D_k = gcd of k-minors, E_k = sum of their squares.
    # E_k are the elementary symmetric polynomials of squared singular values.
    divisors, es = [1], [1]
    for k in range(1,len(a)+1):
        minors = [det(submatrix(a,I,J))
                  for I in combinations(range(len(a)),k)
                  for J in combinations(range(len(a[0])),k)]
        d = gcd(*minors)
        if not d:
            break
        assert d % divisors[-1] == 0
        divisors.append(d)
        es.append(sum(x*x for x in minors))
    smith = tuple(b//a for a,b in zip(divisors,divisors[1:]))
    assert smith and all(y % x == 0 for x,y in zip(smith,smith[1:]))
    return smith, tuple(es)


def inertia(es, a, b):
    """Number of squared singular values strictly above, and equal to, a/b.

    Count sign changes of b^r * det(((x+a)/b)I-G) on its nonzero
    coefficients. Descartes is exact since all roots are real. Here G omits
    zero eigenvalues. Return the order at x=0 as the equality count.
    """
    r = len(es)-1
    coeff = [sum((-b)**k*es[k]*comb(r-k,j)*a**(r-k-j)
                 for k in range(r-j+1)) for j in range(r+1)]
    sign = [x>0 for x in coeff if x]
    return sum(x != y for x,y in zip(sign,sign[1:])), next(i for i,x in enumerate(coeff) if x)


@lru_cache(None)
def root_floor(es, j, b):
    """floor(b * j-th largest squared singular value)."""
    lo, hi = 0, b*es[1]+1
    while hi-lo>1:
        m = (hi+lo)//2
        n, eq = inertia(es, m, b)
        if n+eq>=j:
            lo = m
        else:
            hi = m
    return lo


@lru_cache(None)
def arch_lower(es, lam, bits):
    """Certified rational lower bound on the product of squared singular values
    raised to the exponents lam. Split off the exact determinant factor first.
    """
    r = len(es)-1
    c = lam[-1] if len(lam)==r else 0
    b = 1 << bits
    a = es[-1]**c
    n = 0
    for j,m in enumerate(lam,1):
        if m>c:
            a *= root_floor(es,j,b)**(m-c)
            n += m-c
    return a,b**n


@lru_cache(None)
def prime_cost(smith, lam):
    p = Counter()
    for s,m in zip(smith,lam):
        for q, v in factors(s).items():
            p[q] += m*v
    return p


def local_product(data, labels):
    combined = Counter()
    for (smith,_),lam in zip(data,labels):
        combined |= prime_cost(smith,lam)
    return prod(p**v for p,v in combined.items())


def check_ineq(data, labels):
    n = sum(labels[0])
    q = local_product(data,labels)**2
    for (smith,es),lam in zip(data,labels):
        # Test the entropy relaxation directly with integers.
        assert q*n**n <= es[1]**n*prod(x**x for x in lam)
        # Also test the stronger singular value bound. No tolerance threshold.
        for bits in (0, 12, 36, 80):
            a,b = arch_lower(es,lam,bits)
            if a>=q*b:
                break
        else:
            raise AssertionError(("unresolved or false",data,labels,q,a,b))
    return q

def matching(i, j):
    """Tensor of two Bell pairs; j is a partition of four sites into pairs."""
    return int(all(((i >> a) & 1) == ((i >> b) & 1) for a,b in j))


def crossing():
    a = ((0,1),(2,3))
    b = ((0,2),(1,3))
    t = tuple(matching(i,a)+2*matching(i,b) for i in range(16))
    s = (1,)*4
    data = [matrix_data(flatten(t,m)) for m in (3,5,6)]
    assert [prod(x) for x,_ in data]==[32,5,27]
    assert local_product(data[:2],(s,s))==160
    assert sum(x*x for x in t)==28
    assert 160>(28//4)**2
    # All three doubled cuts. Check order-independence of NONVANISHING,
    # and compatibility of each determinant vector with all four singleton types.
    u = tensor_power(t,4)
    ans = []
    for order in permutations((3,5,6)):
        v = u
        for j,m in enumerate(order):
            v = split(v,m,4,True)[s]
            assert len(v)==24
            if j==1 and set(order[:2])=={3,5}:
                ans.append(sum(abs(x) for x in v.values()))
            for single in (1,2,4,8):
                assert list(split(v,single,2,True)) == [(2,2)]
        assert v
    # Compute the normalized determinant overlaps independently as ordinary sums.
    coords = ((0,1,2,3),(0,2,1,3),(0,3,1,2))
    sign = {p:(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
            for p in permutations(range(4))}
    def eps(words, order):
        x,y,z,w = order
        def col(i,j):
            return tuple(2*((a>>i)&1)+((a>>j)&1) for a in words)
        return sign.get(col(x,y),0)*sign.get(col(z,w),0)
    vs = [tuple(eps(w,c) for w in product(range(16),repeat=4)) for c in coords]
    gram = [[sum(x*y for x,y in zip(u,v)) for u in vs] for v in vs]
    assert all(abs(gram[i][j]) == (576 if i==j else 288)
               for i,j in product(range(3), repeat=2))
    print("crossing 12|34,13|24: d=32,5, norm^2=28, 160>49, orbit l1",ans)
    print("determinant Gram",gram,"; all six orders nonzero; singleton shapes (2,2)")


def qubits_3():
    # W family and a parity-supported semistable tensor.
    w = (0,2,3,0,5,0,0,0)
    a = (1,0,0,6,0,2,3,0)
    b = (1,0,0,4,0,2,2,0)
    masks = (1,2,4)
    for t, name, expected in [(w,"W",[2,3,5]),(a,"even(2,3)",[2,3,1]),(b,"even(2,2)",[2,2,2])]:
        data = [matrix_data(flatten(t,m)) for m in masks]
        assert [prod(u) for u,e in data] == expected
        r = tuple(len(u) for u,e in data)
        for n in TABLE:
            labels = {lam for lam,v in joint(t,masks,n,r,True)}
            assert labels
            for lam in labels:
                check_ineq(data,lam)
            if n==3 and name=="W":
                assert ((2,1),)*3 in labels
                assert local_product(data,((2,1),)*3)==30
            if n==4:
                assert (((2,2),)*3 in labels)==(name!="W")
        print(name,"d",expected,"norm^2",sum(x*x for x in t),
              "uniform n=4",((2,2),)*3 in labels)
    assert prod((2,3,5))*2>sum(x*x for x in w)
    # Check the possible cumulative 2-adic factors in the compatible lattice example.
    t0 = (1,0,0,1,0,1,1,0)
    assert all(x == y*2**((i&1)+((i>>1)&1)) for i,(x,y) in enumerate(zip(b,t0)))
    assert all(prod(matrix_data(flatten(t0,m))[0])==1 for m in masks)


def equality_family():
    # Multiplication by a primitive Gaussian integer on each leaf of a GHZ tensor.
    def gp(a,b,power):
        c,d=1,0
        for _ in range(power):
            c,d=c*a-d*b,c*b+d*a
        assert gcd(c,d)==1 and c*c+d*d==(a*a+b*b)**power
        return c,d
    seed = [(1,1),(1,2),(2,3),(1,4),(2,5)]
    for pairs in ([(1,1),(1,2),(1,0)],seed[:3],seed[:4],seed,
                  [gp(1,2,7),gp(2,3,4),gp(1,4,3)]):
        k=len(pairs)
        mats = [((a,-b),(b,a)) for a,b in pairs]
        norms = [a*a+b*b for a,b in pairs]
        t = tuple(sum(prod(m[(i>>j)&1][s] for j,m in enumerate(mats))
                      for s in (0,1)) for i in range(1<<k))
        assert sum(x*x for x in t) == 2*prod(norms)
        masks = tuple(range(1,1<<(k-1)))
        data=[]
        for m in masks:
            a = matrix_data(flatten(t,m))
            u,es = a
            assert len(u)==2 and es==(1,2*prod(norms),prod(norms)**2)
            q = min((m,(1<<k)-1-m),key=int.bit_count)
            assert prod(u)==(norms[q.bit_length()-1] if q.bit_count()==1 else 1)
            data.append(a)
        # Simultaneous flatness on any given tree follows analytically.
        labels = ((2,2),)*len(masks)
        assert local_product(data,labels) == prod(norms)**2
        if k==3:
            assert ((2,2),)*3 in dict(joint(t,(1,2,4),4,(2,2,2),True))
        print("rotated GHZ",k,"norms",norms,"norm^2",2*prod(norms),
              "all split ranks and determinants OK")


def cases():
    # Exhaust all nonzero binary-supported 2x2x2 tensors after anisotropic integer scaling.
    for bits in range(1,256):
        yield "3-site",tuple(((bits>>i)&1)*(2 if i&1 else 1)*(3 if i&2 else 1)
                             *(5 if i&4 else 1) for i in range(8)),(1,2,4),(2,3,4)
    rng = Random(1172026)
    masks = (1,2,4,8,3)
    for j in range(66):
        raw = [rng.choice((0,0,0,1,1,-1,2,-3)) for i in range(16)]
        raw[0]=1
        t = tuple(a*(2 if i&1 else 1)*(3 if i&8 else 1)*(5 if i%4==1 else 1)
                  for i,a in enumerate(raw))
        yield "4-site",t,masks,((2,3,4) if j<12 else (2,3))
    # Vary the rank of the internal cut.
    for d in (2,3,4):
        for q in (5,7,11):
            vals = [0]*16
            for i in range(d):
                vals[5*i] = (q if i else 1)*(2 if i & 1 else 1)
            yield "internal",tuple(vals),masks,(2,3,4)
    # Integer tensor with R=4 and exact equality in the prime selection bound.
    for a,b in ((3,4),(5,12),(7,24),(20,21)):
        for c,d in ((8,15),(9,40)):
            # A and B have orthogonal rows of prescribed Euclidean length.
            m = ((a,b),(-b,a))
            n = ((c,d),(-d,c))
            vals = tuple(m[i&1][(i>>2)&1]*n[(i>>1)&1][(i>>3)&1] for i in range(16))
            yield "orthogonal",vals,masks,(2,3,4)


def run():
    crossing()
    qubits_3()
    equality_family()
    counts = Counter()
    nt,nc,nshapes,nstrict=0,0,0,0
    for kind,t,masks,ns in cases():
        nt+=1
        data = [matrix_data(flatten(t,m)) for m in masks]
        ranks = [len(u) for u,e in data]
        for n in ns:
            nc += 1
            found = False
            for labels,v in joint(t,masks,n,ranks,True):
                found = True
                q = check_ineq(data,labels)
                one = max(prod(u**a for u,a in zip(smith,lam))
                          for (smith,_),lam in zip(data,labels))
                nstrict += (one*one < q)
                counts[kind,n]+=1
                nshapes+=1
            assert found
    print("tensors",nt,"tensor/degree tests",nc,"jointly feasible shapes",nshapes)
    print("strict improvement over every single finite cut",nstrict)
    print("by family and degree",sorted(counts.items()))
    print("PASS: exact integer tests, including the stronger singular-value bound")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assertions")
    run()
