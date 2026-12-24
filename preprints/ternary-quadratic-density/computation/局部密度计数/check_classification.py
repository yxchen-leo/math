"""Exact finite cross-check of both hand classifications. Python 3.10+."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
SPECTRA = json.loads((ROOT / 'series.json').read_bytes())
HALF = F(1, 2)
ONE = F(1)


def height(x):
    return (x.denominator & -x.denominator).bit_length() - 1


def R(x):
    return F(1, 8) + x/4


def S(x):
    return (1+x)/4


def union(*groups):
    out = set()
    for g in groups:
        assert out.isdisjoint(g)
        out.update(g)
    return out


def image(phi, vals):
    return {phi(x) for x in vals}


def repeat_R(vals, count):
    r = vals
    for _ in range(count):
        r = image(R, r)
    return r


def bounded(vals, h):
    return {x for x in vals if height(x) <= h}


def orbit(vals, h):
    result = set()
    for j in range(h+4):
        assert vals.isdisjoint(result)
        result.update(vals)
        vals = bounded(image(R, vals), h+3)
        if not vals:
            break
    assert not vals
    return result


def three(h):
    one = {ONE, F(5, 6)}
    J = one | {F(3,4)}
    P = one.copy()
    B = one | {F(7,8)}
    C = set()
    for j in range(2, h+3):
        b = HALF + F(5, 3 << j)
        P.update({HALF + F(1, 2**j), b})
        B.add(b)
        if j >= 4:
            C.add(HALF + F(7, 2**j))
            if j % 2 == 0:
                P.update({F(2, 3) + F(1, 3 << j), F(2, 3) + F(1, 2**j)})
    B.update(C)
    D = P | orbit(union(B, image(S, P)), h)
    O = union(image(S, J), image(R, B - {F(5, 6)}), image(R, image(S, J)),
              repeat_R(B-C, 2), repeat_R(one, 3), orbit(repeat_R({HALF}, 2), h))
    return bounded(D, h), bounded(O, h)


def four(h):
    N = h//2 + 4
    T = {F(5, 6) + F(1, 6 * 4**k) for k in range(N)}
    K = {F(2, 3) + F(1, 3 * 4**k) for k in range(N)}
    J = T | K
    A = T.copy()
    E = set()
    for x in T:
        for s in range(h+2):
            A.add(HALF + x / (2 << s))
            E.add(F(2, 3) + ((1+x)/2 - F(2, 3)) / 4**s)
    P = bounded(A | E, h+1)
    A = bounded(A, h+1)
    D = P | orbit(union(A, image(S, P)), h)
    O = union(image(S, J), image(R, A), image(R, image(S, J)), repeat_R(A, 2),
              repeat_R(T, 3), orbit(repeat_R({x/2 for x in T}, 2), h))
    return bounded(D, h), bounded(O, h)

def counts(key, h):
    s = SPECTRA[key]
    a = s['numerator'][:] + [0]*(h+1)
    for _ in range(s['power']):
        for i in range(2, len(a)):
            a[i] += a[i-2]
    return a[:h+1]


def check(n, constructor, h):
    D, O = constructor(h)
    assert all(F(1, 6) < x <= 1 and x.numerator % 2 == 1 for x in D)
    expect = {x for x in D if 2*x in D or 4*x in D}
    assert O == expect, (sorted(O - expect)[:5], sorted(expect - O)[:5])
    primitive = Counter(map(height, D))
    removed = Counter(map(height, O))
    pk = f'{n}/measure/all/primitive'
    ak = f'{n}/measure/all/arbitrary'
    assert [primitive[i] for i in range(h+1)] == counts(pk, h)
    all_values = [0]*(h+1)
    for u in range(h+1):
        all_values[u] = (all_values[u-1] if u else 0) + primitive[u] - removed[u]
    assert all_values == counts(ak, h)
    print(n, 'heights 0..'+str(h), 'primitive', len(D), 'overlap', len(O),
          'all', sum(all_values), flush=True)
    return D


def compare():
    if not __debug__:
        raise SystemExit('Use Python without -O')
    # This part uses the hand formulae and rational comparisons only.
    D = {n: check(n, func, 60) for n, func in ((3, three), (4, four))}
    # Further finite check using the companion table routine.
    import verify
    for n in (3, 4):
        expected = bounded(D[n], 12)
        direct = bounded({verify.density(t) for t in verify.primitive(n, 22)}, 12)
        assert expected == direct, (expected-direct, direct-expected)
        print(n, 'heights 0..12, matched fractions individually', len(expected))
    print('PASS')


if __name__ == '__main__':
    compare()
