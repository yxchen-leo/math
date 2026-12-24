"""Exact Python reference and unbounded-integer replay for cycle_search.c.

    python cycle_exact.py search 3 9 65536 15
    python cycle_exact.py replay audit/cycle_*.log

The reference deliberately omits most C pruning. A WIDE record describes
an entire unprocessed node; restarting that node may duplicate work but
cannot remove a solution. Each file must have a complete END record. When
the C run was partitioned, check separately that all parts are supplied.
"""
from collections import Counter
from math import gcd
from pathlib import Path
from glob import glob
from time import monotonic
import sys


def need(ok, where):
    if not ok:
        raise ArithmeticError(where)


def upper(a, b, k, m):
    # w >= max(m,2*f+1), k*f*(w-f) <= a*w+b.
    def ok(f):
        return (k*f-a)*max(m, 2*f+1) <= b+k*f*f
    hi, lo = (2*(a*m+b))//(k*m), 0
    if ok(hi):
        return hi
    while lo+1 < hi:
        f = (hi+lo)//2
        if ok(f):
            lo = f
        else:
            hi = f
    return lo


def combine(R, M, p, q, N):
    """Add p*w+q=0 mod N to w=R mod M."""
    a, b = p*M, p*R+q
    g = gcd(a, N)
    if b % g:
        return None
    J = N//g
    u = ((-b//g)*pow(a//g, -1, J)) % J
    return R+M*u, M*J


def final_values(A, K, ds, a, b, lo, hi, m, stats):
    # For f >= f0, w=f+(a*f+b)/(K*f-a) <= hi+(a*f0+b)/(K*f0-a).
    if hi-lo > 1000:
        R, M = 1, 2
        for i, (p, q) in enumerate(A):
            # Every x_i is odd. For odd d_(i+1), d_(i+1) divides x_i.
            ans = combine(R, M, p, q-K, 2*K)
            if ans is None:
                return
            R, M = ans
            e = ds[(i+1) % len(ds)]
            if e % 2 == 1:
                ans = combine(R, M, p, q, e*K)
                if ans is None:
                    return
                R, M = ans
        skip = 0
        while lo+skip <= hi:
            cut = lo+skip
            top = hi+(a*cut+b)//(K*cut-a)
            if top < m+M*(skip+2):
                for w in range(m+(R-m) % M, top+1, M):
                    stats['by_w'] += 1
                    yield w
                hi = cut-1
                break
            skip = max(1, 2*skip)
    for f in range(lo, hi+1):
        stats['by_f'] += 1
        w, rem = divmod(b+K*f*f, K*f-a)
        if not rem and w >= max(m, 2*f+1) and w % 2:
            yield w


def solve(n, peak, low, R, A, K, ds, L):
    stats = Counter()

    def visit(R, A, K, L):
        d = len(R)
        stats[d] += 1
        m = low
        for i, row in enumerate(A):
            goal = max(low, 2*(ds[i] or L[i])+1, peak if i == 0 else 0)
            z = K*goal-row[-1]
            if z > 0:
                c = sum(row[:-1])
                if not c:
                    return
                m = max(m, (z+c-1)//c)
        priority = L.copy()
        for j, i in enumerate(R):
            # Rotate to a maximum at 0. It is an additive output.
            if d == n and i != 0:
                break
            vec = [p+q for p, q in zip(A[i-1], A[i-2])]
            a, b = sum(vec[:-1]), vec[-1]
            lo = max(L[i], vec[j]//K+1)
            hi = 1 if d == n else upper(a, b, K, m)
            if lo > hi:
                continue
            if d == 1:
                for w in final_values(A, K, ds, a, b, lo, hi, m, stats):
                    vals = [divmod(p*w+q, K) for p, q in A]
                    if any(rem or v < low or v % 2 == 0 for v, rem in vals):
                        continue
                    x = [v for v, _ in vals]
                    if x[0] < max(peak, max(x)):
                        continue
                    stats['integral'] += 1
                    if all(x[v] == (g := gcd(x[v-1], x[v-2])) +
                           (x[v-1]+x[v-2])//g for v in range(n)):
                        raise RuntimeError(('ODD CYCLE', x))
                return
            other = R[:j]+R[j+1:]
            for f in range(lo, hi+1):
                H = K*f-vec[j]
                U = vec[:j]+vec[j+1:-1]+[b+K*f*f]
                B = []
                for row in A:
                    raw = [u*row[j]+q*H for u, q in zip(U, row[:j]+row[j+1:])]
                    need(all(z % K == 0 for z in raw), 'Bareiss division')
                    B.append([z//K for z in raw])
                ds[i] = f
                visit(other, B, H, priority)
            ds[i] = 0
            priority[i] = hi+1
    visit(R, A, K, L)
    return stats


def search(n, peak=65536, low=15):
    need(n >= 3 and peak >= 11 and low > 0, 'range')
    A = [[int(i == j) for j in range(n)]+[0] for i in range(n)]
    start = monotonic()
    s = solve(n, peak, low, list(range(n)), A, 1, [0]*n, [1]*n)
    print('period', n, 'peak>=', peak, 'low>=', low, 'stats', dict(s),
          'seconds', round(monotonic()-start, 3), flush=True)


def replay(path):
    count = 0
    finished = False
    stats = Counter()
    with Path(path).open(encoding='utf-8-sig') as f:
        for raw in f:
            parts = raw.split()
            if not parts:
                continue
            need(not finished, 'trailing data')
            if parts[0] == 'end':
                need('deferred='+str(count) in parts, 'deferred count')
                finished = True
                continue
            need(parts[0] == 'WIDE', 'invalid or incomplete record: '+raw[:100])
            n, peak, low, line, r, K, *values = map(int, parts[1:])
            need(peak >= 11 and 1 <= r <= n and K > 0, 'header')
            need(len(values) == r+2*n+n*(r+1), 'record length')
            R = values[:r]
            ds = values[r:r+n]
            L = values[r+n:r+2*n]
            for i in R:
                ds[i] = 0
            data = values[r+2*n:]
            rows = [data[i*(r+1):(i+1)*(r+1)] for i in range(n)]
            stats.update(solve(n, peak, low, R, rows, K, ds, L))
            count += 1
    need(finished, 'missing end: '+path)
    print(path, 'replayed', count, 'stats', dict(stats), flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'search':
        for n in range(int(sys.argv[2]), int(sys.argv[3])+1):
            search(n, *map(int, sys.argv[4:]))
    elif sys.argv[1] == 'replay':
        specs = [path for arg in sys.argv[2:] for path in glob(arg)]
        need(specs, 'no files')
        for name in specs:
            replay(name)
    else:
        raise SystemExit('choose search or replay')
