"""Exact reference and WIDE replay for ray_tree.c. No period bound.

Every successful run must exhaust the stack. An open computation,
a CANDIDATE, or a missing END record is NOT a completed exclusion.
The congruence tests below are necessary; they need not be sufficient.
"""
from collections import Counter
from functools import lru_cache
from glob import glob
from math import gcd, isqrt
from time import monotonic
from pathlib import Path
import sys


@lru_cache(200000)
def divisors(k):
    return tuple(
        e for d in range(1, isqrt(k)+1) if k % d == 0
        for e in ((d, k//d) if d*d != k else (d,)))


def search(a, b, stats):
    # x,y primitive slopes, r,s intercepts, V mod M is forced on the
    # starting scale, trail records earlier non-proportional phases.
    stack = [(b, 1, 0, a+b, 0, 2, (), 1)]
    while stack:
        x, y, r, s, V, M, trail, k = stack.pop()
        if gcd(x, y) != 1:
            raise ArithmeticError('lost primitivity')
        if x == y:  # forced (1,1) forever by parity
            continue
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'], k)
        stats['maximum'] = max(stats['maximum'], x, y)
        stats['peakM'] = max(stats['peakM'], M)
        D = x*s-y*r
        if (x+r) % 2 != 1 or (y+s) % 2 != 1:
            raise ArithmeticError('lost complementary parity')
        if D == 0:
            stats['alignments'] += 1
            if (x, y) == (a, b):
                raise RuntimeError(('CANDIDATE', a, b, r//x, k, V, M, trail))
            if (x+y) % 2 or r % x or r//x != s//y:
                raise ArithmeticError('bad proportional phase')
            stack.append((y, 1, s, r//x+x+y, V, M, trail, k+1))
            continue
        # This is also gcd(x+y,r+s) because x and y are coprime.
        for e in divisors(gcd(x+y, D)):
            if (x+y-e) % 2:
                continue
            z = (x+y)//e
            t = e+(r+s)//e
            if (r+s) % e or z*s-(y*t) != D//e-e*y:
                raise ArithmeticError('determinant identity')
            if (z+t) % 2 == 0:
                continue
            # Force x*V+r=0 mod e and then check simultaneous gcds
            # at every earlier non-proportional phase modulo L.
            d = gcd(M, e)
            A = x*V+r
            if A % d:
                continue
            J = e//d
            U = V+M*((-A//d)*pow(x*(M//d), -1, J) % J)
            L = M*J
            updated = trail+((x, y, r, s, e),)
            if any(gcd(i*U+u, j*U+v, L) != f for i, j, u, v, f in updated):
                continue
            stack.append((y, z, s, t, U, L, updated, k+1))


def region(low, high):
    stats = Counter()
    start = monotonic()
    for a in range(3, high+1, 2):
        for b in range(3, high+1, 2):
            if max(a, b) < low or gcd(a, b) != 1:
                continue
            stats['roots'] += 1
            search(a, b, stats)
    print(low, high, dict(stats), 'seconds', round(monotonic()-start, 3), flush=True)


def replay(path):
    stats = Counter()
    wide = set()
    end = False
    with Path(path).open(encoding='utf-8-sig') as file:
        for line in file:
            parts = line.split()
            if not parts:
                continue
            if end:
                raise RuntimeError('trailing data')
            if parts[0] == 'END' and 'candidates=0' in parts and 'wide='+str(len(wide)) in parts:
                end = True
            elif parts[0] == 'WIDE':
                a, b = map(int, parts[1:])
                wide.add((a, b))
                search(a, b, stats)
            else:
                raise RuntimeError(line)
    if not end:
        raise RuntimeError('no complete END record')
    print(path, 'replayed', len(wide), dict(stats), flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'search':
        region(int(sys.argv[2]), int(sys.argv[3]))
    elif sys.argv[1] == 'replay':
        files = [path for arg in sys.argv[2:] for path in glob(arg)]
        if not files:
            raise RuntimeError('no log files')
        for name in files:
            replay(name)
    else:
        raise SystemExit('python ray_tree.py search 1 1501 | replay logpattern')
