"""Independent direct enumeration for small diagrams and structured examples."""
import argparse
import csv
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path
from inverse import recover
from pfaffian import power_sums, series, logarithm


def parts(n, m=None):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, m or n), 0, -1):
            for tail in parts(n-i, i):
                yield (i,)+tail


def transpose(lam):
    return tuple(sum(x > i for x in lam) for i in range(lam[0] if lam else 0))


@cache
def down(lam):
    if not lam:
        return (1,)
    z = []
    for i, h in enumerate(lam):
        if i+1 < len(lam) and lam[i+1] == h:
            continue
        z.append(down(lam[:i]+((h-1,) if h > 1 else ())+lam[i+1:]))
    return (1,)+tuple(map(sum, zip(*z)))


@cache
def up(lam, k):
    if not k:
        return 1
    ways = up(lam+(1,), k-1)
    for i, h in enumerate(lam):
        if not i or lam[i-1] > h:
            ways += up(lam[:i]+(h+1,)+lam[i+1:], k-1)
    return ways


def raw(lam, h):
    v = down(lam)
    n = sum(lam)
    return [Q(v[n-i]*factorial(n), v[n]*factorial(n-i)) if i <= n else 0
            for i in range(h+1)]


def orientation(lam):
    p = power_sums(lam, 2*isqrt(sum(lam)))
    r = next((j for j in range(2, len(p), 2) if p[j]), 0)
    return (transpose(lam) if p[r] < 0 else lam), r


def small(last, order):
    for n in range(last+1):
        h = max(1, 4*isqrt(n))
        by_z = {}
        count = separate = selfdual = skipped = 0
        for lam in parts(n):
            count += 1
            b = raw(lam, max(n, h))
            assert series(power_sums(lam, len(b)-1)) == b, lam
            v = down(lam)
            for j in range(order+1):
                assert up(lam, j) == sum(comb(j, i)*v[i]*up((), j-i)
                                         for i in range(min(n, j)+1))
            a, r = orientation(lam)
            if a == lam:
                separate += 1
                selfdual += not r
                skipped += r > 2
            z = tuple(logarithm(b[:h+1]))
            by_z.setdefault(z, set()).add(a)
        for z, expected in by_z.items():
            got = recover(z)
            assert got == sorted(expected) and len(got) <= 2, (n, z, got, expected)
        yield (n, h, count, separate, selfdual, skipped, len(by_z),
               sum(len(s) > 1 for s in by_z.values()))


def from_odd_radii(a, b):
    cells = set()
    for i, (x, y) in enumerate(zip(sorted(a, reverse=True), sorted(b, reverse=True))):
        cells.update((i, j) for j in range(i, i+(x+1)//2))
        cells.update((j, i) for j in range(i, i+(y+1)//2))
    return tuple(sum(t == i for t, _ in cells) for i in range(1+max(t for t, _ in cells)))


def high_r():
    for r, a, b in [
            (6, (5, 11, 19, 27), (1, 9, 23, 25)),
            (8, (23, 31, 61, 63), (9, 47, 49, 67)),
            (8, (3, 5, 23, 29, 31, 41), (1, 13, 19, 25, 37, 39))]:
        lam = from_odd_radii(a, b)
        expected, first = orientation(lam)
        assert first == r
        h = 4*len(a)
        # The powers here are independently computed from row differences.
        p = [0]+[sum(Q((2*row-2*i-1)**j-(-2*i-1)**j, 2**j)
                     for i, row in enumerate(lam)) for j in range(1, h+1)]
        assert p == power_sums(lam, h)
        z = logarithm(series(p))
        assert recover(z, len(a)) == [expected]
        print("structured", "n", sum(lam), "rank", len(a), "r", r, "OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--last", type=int, default=18)
    ap.add_argument("--up", type=int, default=6)
    ap.add_argument("--save", action="store_true")
    a = ap.parse_args()
    rows = []
    for row in small(a.last, a.up):
        print(*row, flush=True)
        rows.append(row)
    high_r()
    if a.save:
        with Path(__file__).with_suffix(".csv").open("w", newline="", encoding="utf-8") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(("n", "orders", "partitions", "orbits", "selfdual", "r_gt_2",
                        "distinct_prefixes", "two_candidate_prefixes"))
            w.writerows(rows)
    print("Small cases:", sum(row[2] for row in rows), "partitions,", sum(row[3] for row in rows),
          "transpose orbits. Exact round trips OK.")


if __name__ == "__main__":
    main()
