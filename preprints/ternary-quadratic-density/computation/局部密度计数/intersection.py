"""Independent calculation by marked residues and inclusion-exclusion.

No import from the tail calculation. No unit scaling normalization. The
representative gaps run through 11 rather than 10. Python 3.10+.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
from math import comb

COST = {1: 1, 3: 1, 5: 1, 7: 1, 'H': 2, 'E': 2}
CUT = 10


def lists(left, path=()):
    if left == 0:
        yield path
        return
    prev = path[-1][1] if path else 0
    for j, (g, cost) in enumerate(COST.items()):
        if cost > left:
            continue
        for step in range(CUT+2 if path else 1):
            if step == 0 and path and str(g) < str(path[-1][0]):
                continue
            yield from lists(left-cost, path+((g, prev+step),))


@lru_cache(None)
def term(g, delta):
    # A value of 2**a U of order >=m, divided by 2**m, modulo 8.
    # Here delta = a-m. A line or nonsplit plane moves in steps of two.
    if g == 'H':
        return tuple(range(0, 8, 1 << min(3, max(0, delta))))
    j = delta if delta >= 0 else delta % 2
    units = (1, 3, 5, 7) if g == 'E' else (g,)
    return tuple(sorted({0} | {u << e & 7 for u in units for e in range(j, 3, 2)}))


@lru_cache(None)
def push(state, terms):
    # Bit 3 records that at least one summand was a unit.
    return tuple(sorted({((v+w) & 7) | (8 if v >= 8 or w & 1 else 0)
                         for v in state for w in terms}))


@lru_cache(60000)
def combine(path, m):
    if not path:
        return (0,)
    g, a = path[-1]
    return push(combine(path[:-1], m), term(g, a-m))


@lru_cache(None)
def possible(states, parity):
    return [(4*((j+parity) % 2)+i, j) for j in range(5)
            for i in range(4) if 8 + (((2*i+1) << j) & 7) in states]


def minima(path):
    absent = 10**4
    last = path[-1][1]
    assert last + 5 < absent
    T = [absent]*8
    for m in range(last+2):
        for i, j in possible(combine(path, m), m % 2):
            if T[i] > m+j:
                T[i] = m+j
        if max(T) <= m+1:
            break
    return tuple(-1 if a == absent else a for a in T)


def patterns(path, T, kind):
    # Positive entries in a canonical digit string. The first position
    # for a measure already includes the shift from 6*d to 3*d.
    digits = defaultdict(int)
    if kind == 'measure':
        for a in T:
            if a >= 0:
                digits[a+1] += 1
        for e in range(max(digits), -2, -1):
            carry, digits[e] = divmod(digits[e], 2)
            if carry:
                digits[e-1] += carry
        assert max(digits.values()) == 1
    else:
        for i, a in enumerate(T):
            if a >= 0:
                digits[a] |= 1 << (i % 4)
    ix = sorted(e for e in digits if digits[e])
    marks = [a+4+(kind == 'measure') for (_,a), (_,b) in zip(path, path[1:]) if b-a >= CUT]
    line = []
    for u, v in zip(ix, ix[1:]):
        if any(u <= z < v for z in marks):
            line.append(-(v-u))  # negative is a free step-two gap
        else:
            line.append(v-u)
    # The first coordinate can be -1. Offset it by two so that the sign
    # still distinguishes singleton coordinates from infinite progressions.
    tag = tuple(digits[v] for v in ix)
    init = ix[0]+2
    assert init > 0
    for scope, start in [('primitive', init), ('arbitrary', -init),
                         ('arbitrary', -init-1)]:
        x = (start, *line)
        yield scope, (tag, tuple(a%2 for a in x)), x

def meet(x, y):
    z = []
    for a, b in zip(x, y):
        if a == b:
            z.append(a)
        elif a < 0 and b < 0:
            z.append(min(a, b))
        elif a < 0 and b >= -a:
            z.append(b)
        elif b < 0 and a >= -b:
            z.append(a)
        else:
            return None
    return tuple(z)


def union(patterns):
    # Update 1_U to 1_U + 1_B - 1_{U intersect B}.
    weights = Counter()
    for x in sorted(patterns):
        changes = Counter({x: 1})
        for y, w in weights.items():
            z = meet(x, y)
            if z is not None:
                changes[z] -= w
        for z, w in changes.items():
            weights[z] += w
            if not weights[z]:
                del weights[z]
    return weights


def rational(groups, k):
    answer = Counter()
    for boxes in groups.values():
        for row, c in union(boxes).items():
            j = sum(abs(v) for v in row) - 2
            dim = sum(v < 0 for v in row)
            assert dim <= k and j >= -1
            for x in range(k-dim+1):
                answer[j+2*x] += c*comb(k-dim, x)*(-1)**x
    if answer[-1]:
        v = answer[-1]
        for i in range(k+1):
            answer[2*i] += v*comb(k, i)*(-1)**i
            answer[2*i-1] -= v*comb(k, i)*(-1)**i
    assert answer[-1] == 0
    m = max(p for p in answer if answer[p])
    return {'power': k, 'numerator': [answer[i] for i in range(m+1)]}


def main():
    if not __debug__:raise SystemExit('Use Python without -O')
    G = defaultdict(lambda: defaultdict(set))
    ans = {}
    for n in range(1, 5):
        G.clear()
        number = 0
        for path in lists(n):
            number += 1
            t = minima(path)
            labels = ['all']
            if n == 3:
                labels.append('anisotropic' if -1 in t else 'isotropic')
            for kind in ('image', 'measure'):
                for scope, key, row in patterns(path, t, kind):
                    for label in labels:
                        G[(kind, label, scope)][key].add(row)
        print('residue intersection', n, number, 'lists', len(G), 'series', flush=True)
        for (kind, label, scope), boxes in G.items():
            d = n - int(scope == 'primitive')
            ans[f'{n}/{kind}/{label}/{scope}'] = rational(boxes, d)
    return ans


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
