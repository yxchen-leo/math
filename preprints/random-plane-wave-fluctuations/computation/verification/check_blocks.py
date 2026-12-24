"""Small independent tests for the moment proof. Uses only integers."""
from itertools import product, combinations
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def check_graphs():
    vertices = range(4)
    choices = [[j for j in vertices if j != i] for i in vertices]
    shapes = Counter()
    for arrows in product(*choices):
        rest = set(vertices)
        while leaves := rest - {arrows[v] for v in rest}:
            rest -= leaves
        lengths = []
        while rest:
            x = y = min(rest)
            k = 0
            while True:
                rest.remove(x)
                k += 1
                x = arrows[x]
                if x == y:
                    break
            assert 2 <= k <= 4
            lengths.append(k)
        shapes[tuple(sorted(lengths))] += 1
    assert shapes == {(2,):48,(3,):24,(4,):6,(2,2):3}
    pairs = list(product(choices[2], choices[3]))
    assert len(pairs) == 9
    for a,b in pairs:
        if (a,b) == (3,2):
            continue
        rest = {2:a,3:b}
        while rest:
            leaves = set(rest) - set(rest.values())
            assert leaves
            for i in leaves:
                rest.pop(i)
    print("No-loop arrow choices:",sum(shapes.values()),"with four free,",len(pairs),"with two free")


def verify_weighted():
    # Six independent weights in the order 01,02,03,12,13,23.
    # Test every possible close-edge pattern, including repeated locations.
    edges = tuple(combinations(range(4),2))
    n = 0
    for vals in product((0,1,3,8), repeat=6):
        b = tuple(max(v for e,v in zip(edges,vals) if i in e) for i in range(4))
        q = b[0]*b[1]*b[2]*b[3]
        tails = [b[i]*b[j] for i,j in reversed(edges)]
        assert q <= sum(v*v*s for v,s in zip(vals,tails))
        for mask in range(64):
            cut = [i for i in range(6) if mask & (1 << i)]
            count = len(cut)
            bound = q if not count else tails[cut[0]] if count==1 else 1
            assert bound <= q + sum(tails[i]+count-1 for i in cut)
            n += 1
    print("Pointwise tests of six edge choices and close-edge masks:",n)


def canonical(a,b,p):
    out = []
    while a<b:
        size = min(a & -a if a else 1<<p, 1<<((b-a).bit_length()-1))
        out.append((a,size))
        a += size
    return out


def check_dyadic():
    total = 0
    for p in range(10):
        n = 1<<p
        for a in range(n+1):
            for b in range(a,n+1):
                parts = canonical(a,b,p)
                sizes = Counter()
                end = a
                for x,size in parts:
                    assert x == end and x%size==0 and size & (size-1)==0
                    assert x < b and x+size <= b
                    if size < n:
                        parent = x//(2*size)*(2*size)
                        assert parent < a or parent+2*size > b
                    end = x+size
                    sizes[size] += 1
                assert end == b
                assert max(sizes.values(),default=0) <= (1 if a==0 else 2)
                total += 1
    print("Canonical dyadic covers of integer intervals up to length 512:",total)


if __name__ == "__main__":
    check_graphs()
    verify_weighted()
    check_dyadic()
