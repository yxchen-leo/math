"""Check both all-height computations and the independent small-height census."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import json
from math import comb
from pathlib import Path

import intersection
import partition
import identities
import check_classification
from dyadic import UNITS, scaled, table, density

DATA = json.loads(Path(__file__).with_name('series.json').read_bytes())


def height(x):
    return (x.denominator & -x.denominator).bit_length()-1


def coefficient(series, h):
    n, f = series['power'], series['numerator']
    if n == 0:
        return f[h] if 0 <= h < len(f) else 0
    return sum(v*comb((h-j)//2+n-1, n-1) for j, v in enumerate(f)
               if j <= h and (h-j) % 2 == 0)


def hand(cap):
    """Construct the primitive ternary densities from the closed formula."""
    P = {Q(1), Q(5,6)}
    B = {Q(1), Q(5,6), Q(7,8)}
    for j in range(2, cap+3):
        b = Q(1,2)+Q(5,3 << j)
        P.update({Q(1,2)+Q(1,2**j), b})
        B.add(b)
        if j >= 4:
            B.add(Q(1,2)+Q(7,2**j))
            if j % 2 == 0:
                P.update({Q(2,3)+Q(1,3 << j), Q(2,3)+Q(1,2**j)})
    V = set(P)
    layer = B | {(1+r)/4 for r in P}
    for k in range(cap+4):
        if k > 0:
            assert not V.intersection(layer)
        V.update(layer)
        layer = {Q(1,8)+r/4 for r in layer}
    return {r for r in V if height(r) <= cap}


def thick(T, a):
    """Table of a value set plus 2**a Z_2 by congruences, without a fourth line."""
    out = []
    for j in range(8):
        r = j // 4
        t = a+(r-a)%2
        if T[j] is not None:
            t = min(t, T[j])
        for v in (a-2, a-1):
            if v < 0 or v % 2 != r or v >= t:
                continue
            for i in range(4*r, 4*r+4):
                if (T[i] is not None and T[i] <= v and
                        (2*(i-j)) % (1 << (a-v)) == 0):
                    t = v
        out.append(t)
    return tuple(out)


def primitive(n, top):
    """Absolute exponent bound. No gap patterns. Rank four via thickening."""
    if n == 4:
        return {thick(t, a) for t in primitive(3, top) for a in range(top+1)}
    L = [(u, b) for u in UNITS for b in range(top+1)]
    P = [(p, b) for p in ('E', 'H') for b in range(top+1)]
    ans = set()
    for m in range(n//2+1):
        for x, y in product(combinations_with_replacement(L, n-2*m),
                            combinations_with_replacement(P, m)):
            if min(b for _, b in x+y) == 0:
                ans.add(table(x+y))
    return ans

def direct(cap):
    assert cap >= 1
    checks = {}
    for n in range(1, 5):
        seen = defaultdict(set)
        for t in primitive(n, cap+10):
            v = max(x for x in t if x is not None)
            r = density(t)
            if n == 3:
                assert (None in t) == (r.denominator % 3 == 0)
            for label in (['all', 'anisotropic' if None in t else 'isotropic']
                          if n == 3 else ['all']):
                for m in range(cap+7):
                    if m+v > cap+6:
                        break
                    d = r / (1 << m)
                    for scope in (['primitive', 'arbitrary'] if m == 0 else ['arbitrary']):
                        if height(d) <= cap:
                            seen[f'{n}/measure/{label}/{scope}'].add(d)
                        if v+m <= cap:
                            seen[f'{n}/image/{label}/{scope}'].add(scaled(t, m))
        for key, values in sorted(seen.items()):
            if key == '3/measure/all/primitive':
                assert values == hand(cap) == check_classification.three(cap)[0]
            if key == '4/measure/all/primitive':
                assert values == check_classification.four(cap)[0]
            if '/measure/' in key:
                c = Counter(map(height, values))
            else:
                c = Counter(max(x for x in t if x is not None) for t in values)
            arr = [c[i] for i in range(cap+1)]
            assert arr == [coefficient(DATA[key], h) for h in range(cap+1)], (key, arr)
            checks[key] = arr
        print('absolute exponent bound', n, 'height through', cap, flush=True)
    assert set(checks) == set(DATA)
    return checks


def closed_form():
    for h in range(501):
        if h == 0:
            t = 2
        else:
            t = 2*h if h % 2 else 3*(h-1)
        j = h // 2
        q = (1+j*(3*j-1)//2 if h % 2 == 0 else max(1, j*(j+2)))
        for n, m in ((3, t), (4, q)):
            assert coefficient(DATA[f'{n}/measure/all/primitive'], h) == m
    for label in ('measure', 'image'):
        for scope in ('primitive', 'arbitrary'):
            f = [DATA[f'3/{label}/{g}/{scope}']['numerator']
                 for g in ('all', 'anisotropic', 'isotropic')]
            length = max(map(len, f))
            a, b, c = [x+[0]*(length-len(x)) for x in f]
            assert a == [u+v for u, v in zip(b,c)]


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O')
    p = ArgumentParser(description=__doc__)
    p.add_argument('--quick', action='store_true')
    p.add_argument('--out', type=Path)
    ns = p.parse_args()
    if not ns.quick:
        assert partition.main() == DATA
        assert intersection.main() == DATA
        print('PASS both all-height computations, 24 rational series', flush=True)
    closed_form()
    identities.main()
    for n, ctor in ((3, check_classification.three), (4, check_classification.four)):
        check_classification.check(n, ctor, 60)
    result = direct(12)
    record = Path(__file__).with_name('initial.json')
    data = (json.dumps(result, indent=1, sort_keys=True)+'\n').encode('ascii')
    if record.exists():
        assert data == record.read_bytes()
    if ns.out:
        ns.out.write_bytes(data)
    print('PASS hand formula and finite census, 24 series, heights 0 through 12')


if __name__ == '__main__':
    main()
