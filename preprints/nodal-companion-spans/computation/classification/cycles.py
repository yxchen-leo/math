"""Finite proof for the split-monomial theorem. Standard Python 3, no dependencies.

Bits of a nonnegative integer are coefficients in F_2[z]. For the negative
tests we reduce modulo z^9 + z^4 + 1 or z^8 + z^4 + z^3 + z^2 + 1. Irreducibility is unnecessary.
"""

POINTS = (107, 221, 229, 237, 341, 350, 373, 390, 405, 419, 443, 458)
EXTRA = (55, 103, 114, 125, 161, 166, 173, 244)
SEEDS = {
    (1, 1): ((1,), (1,)),
    (2, 3): ((3,4), (2,3,4)),
    (3, 3): ((3,4), (3,4)),
    (6, 7): ((7,12,16), (6,7,8,12,16)),
    (1, 3): ((2,), (1,2)),
    (1, 4): ((2,3,4), (1,3,4)),
    (1, 5): ((2,3,4), (1,2,3,4)),
    (2, 7): ((4,), (2,3,4)),
    (2, 11): ((4,7,12,16), (2,3,4,6,7,8,12,16)),
    (3, 7): ((6,8), (3,4,6,8)),
    (3, 10): ((6,7,8,12,16), (3,7,12,16)),
    (3, 12): ((6,7,8,12,16), (3,5,7,12,16)),
    (3, 13): ((6,7,12,16), (3,4,5,7,8,12,16)),
    (6, 15): ((12,16), (6,7,8,12,16)),
}


def check(ok, info):
    if not ok:
        raise ArithmeticError(info)


def times(x, y, mod):
    v = 0
    while y:
        if y & 1:
            v ^= x
        y >>= 1
        x <<= 1
        if mod and x >= (1 << (mod.bit_length() - 1)):
            x ^= mod
    return v


def evaluate(z, a, b, mod=529):
    def mul(x, y):
        return times(x, y, mod)

    def pow_(x, n):
        v = 1
        while n:
            if n & 1:
                v = mul(v, x)
            n >>= 1
            x = mul(x, x)
        return v

    def apply(p, x):
        v = 0
        for n in p:
            v ^= pow_(x, n)
        return v

    r = mul(z, z ^ 1)
    t, y = mul(z, r), mul(z ^ 1, r)
    if a == 'aux':
        return mul(y, pow_(apply(b, t), 4))
    if a == 'coords':
        return (t, y)
    if a == 'seed':
        p, q = SEEDS[b]
        return apply(p, t) ^ apply(q, y)
    return mul(pow_(z, a), pow_(z ^ 1, b))


def test(a, b):
    def witness(bit):
        total = 0
        for z in POINTS:
            total ^= evaluate(z ^ bit, a, b)
        return total
    w = 0
    for z in EXTRA:
        w ^= evaluate(z, a, b, 285)
    return witness(0), witness(1), w


def boundary():
    # Predecessors of (l, 2l), using the two sets of possible square roots.
    # Equality b=2a-1 implies a=l, b=2l-1. Equality b=2a+1
    # implies a=l-1, b=2l-1. The odd entry excludes dilation.
    first = {a for a,b in SEEDS if b == 2*a-1}
    second = {a+1 for a,b in SEEDS if b == 2*a+1}
    check(first == {1,2} and second == {2,4}, (first, second))
    hits = {(2*l-1,4*l-1) for l in first} | {(2*l-2,4*l-1) for l in second}
    check(hits == {(1,3), (3,7), (2,7), (6,15)}, hits)
    return hits


def run():
    for bit, points, mod in ((0, POINTS, 529), (1, POINTS, 529), (0, EXTRA, 285)):
        coords = [evaluate(z ^ bit, 'coords', 0, mod) for z in points]
        for side in zip(*coords):
            check(all(side.count(x) % 2 == 0 for x in side), side)
        if bit == 0:
            print('t,y for modulus', mod, coords)
    # In the polynomial ring itself, z encoded as 2. No reduction here.
    for ij in SEEDS:
        check(evaluate(2, 'seed', ij, False) == evaluate(2, *ij, False), ij)
    small = {}
    for a, b in SEEDS:
        for k in (1, 2, 4, 8, 16):
            for e, f in ((1, 1), (2, 1), (1, 2)):
                i, j = 2*k*a-e, 2*k*b-f
                if 1 <= i <= j and j != 2*i:
                    sums = test(i, j)
                    check(((i,j) in SEEDS) == (sums == (0,0,0)), (i,j,sums))
                    small[i, j] = sums
    check(len(small) == 196, 'case count')
    hits = {ij for ij,v in small.items() if not any(v)}
    check(hits | boundary() == set(SEEDS), hits)
    print('Small nonzero obstructions:', sum(any(w) for w in small.values()))
    print('Requiring the second ring:', [(ij, w) for ij, (u,v,w) in small.items() if not (u or v) and w])
    forms = sorted({p for pq in SEEDS.values() for p in pq})
    check(len(forms) == 19, forms)
    for p in forms:
        sums = test('aux', p)
        check(sums[0] != 0, p)
        print('Auxiliary', p, sums)


if __name__ == '__main__':
    run()
