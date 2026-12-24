"""Independent finite subchecks by column elimination over GF(2).

There is no use of translation, adjusted rows, or inversion here.
See the text for the uniform bound on possible preimages.
"""
from functools import cache


@cache
def columns(n):
    # Powers of u^3+u^2 and u^3+u.
    if n == 0:
        return 1, 1
    a, b = columns(n-1)
    return (a << 3) ^ (a << 2), (b << 3) ^ (b << 1)


def mon(i, j):
    x = 1 << i
    for _ in range(j):
        x ^= x << 1
    return x


def check(limit=72):
    seeds = {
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
        (1, 1): ((1,), (1,)),
        (2, 3): ((3,4), (2,3,4)),
        (3, 3): ((3,4), (3,4)),
        (6, 7): ((7,12,16), (6,7,8,12,16)),
    }
    cols = {}
    used = -1

    def reduce_mod(f):
        while f:
            b = f & -f
            if b not in cols:
                return f
            f ^= cols[b]
        return 0

    def member(f):
        nonlocal used
        # Degree in the original variable u is f.bit_length()-1.
        bound = (4*(f.bit_length()-1)) // 3
        while used < bound:
            used += 1
            for col in columns(used):
                z = reduce_mod(col)
                if z:
                    cols[z & -z] = z
        if len(cols) != 2*used+1:
            raise RuntimeError('unexpected rank')
        return reduce_mod(f) == 0

    def at(pq):
        result = 0
        for j, exps in enumerate(pq):
            for e in exps:
                result ^= columns(e)[j]
        return result

    for ij, pair in seeds.items():
        if mon(*ij) != at(pair):
            raise RuntimeError(('expansion', ij))
    forms = set(q for pq in seeds.values() for q in pq)
    for p in sorted(forms):
        z = at(([4*e for e in p], ()))
        if member((z << 3) ^ (z << 1)):
            raise ValueError(('auxiliary', p))
    cases = set()
    for a, b in seeds:
        k = 1
        while k < 32:
            for i in range(2*k*a-2, 2*k*a):
                for j in range(2*k*b-2, 2*k*b):
                    if i % 2 + j % 2 > 0 and 0 < i <= j and j != i+i:
                        cases.add((i, j))
            k *= 2
    hits = [ij for ij in sorted(cases) if member(mon(*ij))]
    others = {(1,3), (3,7), (2,7), (6,15)}
    if set(hits) | others != set(seeds) or len(cases) != 196 or len(forms) != 19:
        raise ValueError((hits, len(cases), forms))
    print('Independent elimination:', len(cases), 'pairs,', len(forms), 'auxiliary cases.')
    print('Splitting pairs:', hits)
    print('Largest input power used:', used, 'rank:', len(cols))

    # Sanity check only, never used in the proof.
    positive = {(i, 2*i) for i in range(1, limit+1)}
    for i,j in seeds:
        while i <= limit:
            positive.add((i,j))
            i,j = 2*i,2*j
    for i in range(1, limit+1):
        f = mon(i, i)
        for j in range(i, 5*limit+1):
            if member(f) != ((i,j) in positive):
                raise ValueError(('extra', i,j))
            f ^= f << 1
    print('Further enumeration:', limit*(9*limit+1)//2, 'pairs and', len(positive), 'hits.')


if __name__ == '__main__':
    check()
