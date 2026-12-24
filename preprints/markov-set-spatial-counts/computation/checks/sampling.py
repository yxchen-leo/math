"""Seeded diagnostics for joint time and position fluctuations, Python 3."""
import argparse
import csv
import random
import itertools
from pathlib import Path
from bisect import bisect_right, insort
from math import sqrt


def one(stream, times):
    # Use the first auxiliary demand only for the centered diagonal statistic.
    s, u, v, ans = [], [], [], {}
    last = 0
    for m in times:
        for i in range(last+1, m+1):
            a, b = stream(), stream()
            insort(s, a)
            j = bisect_right(s, b)
            if i != 1 and j < len(s):
                s.pop(j)
            u.append(a/i)
            v.append(b/i)
        for x in (0.25, 0.5, 1.0):
            w = x/m
            score = sum(z <= w for z in u)-sum(z <= w for z in v)
            ans[m, x] = (bisect_right(s, x), score)
        last = m
    return ans


def covariance(a, b):
    return (sum(x*y for x, y in zip(a, b))-sum(a)*sum(b)/len(a))/(len(a)-1)


def limit(m, x, n, y):
    h = min(m, n)
    return h*h*min(x/m, y/n) - 2*x*y*h**3/(3*m*n)


def diag(m, x, n, y):
    h = min(m, n)
    return (h*(h+1)*min(x/m, y/n)-x*y*h*(h+1)*(2*h+1)/(3*m*n))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--trials", type=int, default=4096)
    ap.add_argument("--seed", type=int, default=102188)
    ap.add_argument("--save", action="store_true")
    args = ap.parse_args()
    stream = random.Random(args.seed).random
    times = (64, 256, 1024, 4096, 16384)
    data = []
    for i in range(args.trials):
        data.append(one(stream, times))
        if (i+1) % 1024 == 0:
            print("trials", i+1, flush=True)
    keys = sorted(data[0])
    k = {q: [r[q][0] for r in data] for q in keys}
    z = {q: [r[q][1] for r in data] for q in keys}
    rows, diagrows = [], []
    for p, q in itertools.combinations_with_replacement(keys, 2):
        m, x = p
        n, y = q
        norm = sqrt(m*n)
        sample = covariance(k[p], k[q])/norm
        row = (m, x, n, y, sample, limit(m, x, n, y)/norm,
               covariance(z[p], z[q])/norm, diag(m, x, n, y)/norm)
        rows.append(row)
        if p == q:
            res = [a-b for a, b in zip(k[p], z[p])]
            row = (m, x, sum(k[p])/args.trials, sample, row[5], row[6], row[7],
                   covariance(res, res)/m, covariance(k[p], z[p])/m)
            print(*(round(t, 6) for t in row), flush=True)
            diagrows.append(row)
    if args.save:
        for file, names, vals in [
            ("sampling", ("m", "x", "mean", "varK_m", "asymptotic", "varZ_m",
                          "varZ_m_exact", "varResidual_m", "covKZ_m"), diagrows),
            ("joint", ("m", "x", "n", "y", "covK", "asymptotic", "covZ", "covZ_exact"), rows)]:
            with Path(__file__).with_name(file+".csv").open("w", newline="", encoding="utf-8") as f:
                w = csv.writer(f, lineterminator="\n")
                w.writerow(("trials", "seed")+names)
                w.writerows((args.trials, args.seed)+tuple(row) for row in vals)


if __name__ == "__main__":
    main()
