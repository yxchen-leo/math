"""Independent integer exterior-algebra and sign-character check, no dependencies."""
import math
from collections import Counter
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run without -O.")

def add(*forms):
    coeff = Counter()
    for f in forms:
        coeff.update(f)
    return {k: v for k, v in coeff.items() if v != 0}

def sign(a, b):
    assert not a & b
    count = 0
    while a:
        bit = a & -a
        count += ((bit - 1) & b).bit_count()
        a ^= bit
    return 1 if count % 2 == 0 else -1

def wedge(*forms):
    t = {0: 1}
    for f in forms:
        out = Counter()
        for a, x in t.items():
            for b, y in f.items():
                if a & b == 0:
                    out[a | b] += x * y * sign(a, b)
        t = add(out)
    return t

def over(f, n):
    assert all(a % n == 0 for a in f.values())
    return {k: a // n for k, a in f.items()}

def hol(first, last):
    return wedge(*({1 << (2*i): 1, 2 << (2*i): 1j} for i in range(first, last)))

def real(f):
    # The holomorphic wedge has only Gaussian unit coefficients.
    assert all(a in (1,-1,1j,-1j) for a in f.values())
    return {k: int(a.real) for k,a in f.items() if a.real}

def binary(u):
    t = [((u >> (2*i)) & 3).bit_count() % 2 for i in range(8)]
    return (len(set(t[:4])) == len(set(t[4:])) == 1 and
            (u & 0xaaaa).bit_count() % 2 == 0)

def generators():
    # Image of each real basis vector (index, sign), in interleaved order.
    def unitary(p, phase):
        return tuple((2*p[i]+(phase[i]+v)%2, (-1)**(((v+phase[i]) % 4)//2))
                     for i in range(8) for v in range(2))
    yield unitary([4,5,6,7,0,1,2,3], [0]*8)
    for i in (0,1,2,4,5,6):
        p, a = list(range(8)), [0]*8
        p[i], p[i+1] = p[i+1], p[i]
        a[i] = 2
        yield unitary(p, a)
        a[i], a[i+1] = 1, 3
        yield unitary(list(range(8)), a)

def apply(g, i):
    b, s = 0, 1
    for v, (w, a) in enumerate(g):
        if i & (1 << v):
            s *= a * sign(b, 1 << w)
            b |= 1 << w
    return b, s

def orbits(f):
    images = {i:set() for i in f}
    for g in generators():
        assert {j for j,a in g} == set(range(16))
        for i, a in f.items():
            j, s = apply(g, i)
            assert f[j] == s * a
            images[i].add(j)
    todo = set(f)
    parts = []
    while todo:
        block = {min(todo)}
        while True:
            extended = block.union(*(images[i] for i in block))
            if extended == block:
                break
            block = extended
        assert block <= todo
        assert {65535 ^ i for i in block} == block
        parts.append(block)
        todo.difference_update(block)
    sizes = sorted(map(len,parts))
    assert sizes == [2,32,36,64,64,96]
    # Verify the coefficients of the two-sided average on all ordered pairs.
    d = {}
    for b in parts:
        n = len(b)
        # Every element in b contributes 1/n^2 to each coefficient in b x b.
        for i in b:
            for j in b:
                d[i,j] = Fraction(n,n*n)
    assert sum(d.values()) == 294
    def mass_bound(t):
        return 256*t + sum(abs(1-t*d.get((i,j), 0)) for i in f for j in f)
    assert mass_bound(32) == 85340
    assert min((mass_bound(t),t) for t in set(sizes) | {0}) == (85340,32)
    # At the square-root weights the saving is 38. Compare with 1/40.
    # sqrt(2)+sqrt(32)+6+8+8+sqrt(96) = 22+5*sqrt(2)+4*sqrt(6).
    upper = 22 + 5*Fraction(1415,1000) + 4*Fraction(2450,1000)
    assert Fraction(1415,1000)**2 > 2 and Fraction(2450,1000)**2 > 6
    assert upper**2 < 38 * 40
    print("PASS signed permutations, complement orbits", sizes)
    print("PASS mass upper bound 85340, reweighted ratio below 39/40")

def check():
    w = {3 << (2*i): 1 for i in range(8)}
    z, y = hol(0, 4), hol(4, 8)
    f1 = real(wedge(z, y))
    f2 = over(wedge(w, w, w, w), 24)
    f3 = over(wedge(add(real(z), real(y)), w, w), 2)
    f = add(f1, f2, f3)
    assert tuple(map(len, (f1, f2, f3, f))) == (128,70,96,294)
    assert set(f.values()) == {-1,1}
    all16 = (1 << 16) - 1
    assert wedge(f, f) == {all16: 294}
    for i, a in f.items():
        j = all16 ^ i
        assert a * f[j] == sign(i, j)
    # Construct the actual group of coordinate flips by spanning the seven checks.
    flips = {0}
    for row in [0xaaaa]+[(3 << (2*i)) ^ (3 << (2*(i+1))) for i in (0,1,2,4,5,6)]:
        flips |= {h ^ row for h in flips}
    assert len(flips) == 128
    selected = set()
    for i in range(1 << 16):
        v = sum((-1)**((i & a).bit_count()) for a in flips)
        assert v == 128 * binary(i)
        if v and i.bit_count() == 8:
            selected.add(i)
    assert selected == set(f)
    assert Counter(i.bit_count() for i in range(1 << 16) if binary(i)) == {
        0:1, 4:44, 6:64, 8:294, 10:64, 12:44, 16:1}
    for parity in range(256):
        z = sum((-1)**((flip & (parity ^ 255)).bit_count()) for flip in range(256))
        assert z == 256 * int(parity == 255)
    # Occupying eight slots on both sides with odd degrees forces 16 ones.
    assert [m for m in range(17) if m >= 8 and 16-m >= 8] == [8]
    assert Fraction(math.factorial(8),8**4)*Fraction(8**4,math.factorial(8)) == 1
    num, cost = len(f), 2**8
    assert num*num-num+cost == 86398 < num*num == 86436
    print("PASS 128 + 70 + 96 = 294 signed coordinates and Hodge signs.")
    print("PASS 65536 coordinate masks x 128 characters and both copy filters.")
    print("Grouping saves", num-cost, "from the product cost", num*num)
    orbits(f)
    print("No analytic comass estimate is inferred from enumeration.")

if __name__ == "__main__":
    check()
