"""Count v_p = 1 in every product (m+1)...(m+n) on a finite rectangle.

Usage: python check_windows.py --starts 1000000 --lengths 1024 --csv windows.csv
Requires NumPy. Uses a difference array indexed by the new right endpoint.
"""
import argparse
import csv
import math
import random
from pathlib import Path
import numpy as np


def primes_upto(limit):
    flags = np.ones(limit + 1, dtype=bool)
    flags[:2] = False
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = False
    return flags


def reference(m, n):
    """Independent check via the prime-power sums for a factorial quotient."""
    answer = 0
    for p in range(2, m+n+1):
        if any(p % d == 0 for d in range(2, math.isqrt(p)+1)):
            continue
        if (m+n)//p - m//p == 1 and (m+n)//(p*p) == m//(p*p):
            answer += 1
    return answer


def enumerate_counts(starts, lengths):
    """Yield (n, counts), with counts indexed by m = 1,...,starts, reused."""
    limit = starts + lengths
    assert 1 <= starts and 1 <= lengths and limit < 2**31
    primes = primes_upto(limit)
    delta = np.zeros(limit+1, dtype=np.int16)
    # When adding x to a window with n-1 preceding terms, each p | x
    # gives +1 if p >= n and p^2 does not divide x, and gives -1 if
    # p < n <= 2p and p^2 does not divide x-p. All other changes are zero.
    # Start at length 1. Each prime switches state at n=p+1 and n=2p+1.
    for p in np.flatnonzero(primes).tolist():
        delta[p::p] += 1
        if p*p <= limit:
            delta[p*p::p*p] -= 1
    counts = np.zeros(starts, dtype=np.int32)
    for n in range(1, lengths+1):
        p = n - 1
        if primes[p]:
            delta[p::p] -= 2
            delta[p*p::p*p] += 1
            delta[p::p*p] += 1
        if p % 2 == 0 and primes[p//2]:
            q = p//2
            delta[q::q] += 1
            delta[q::q*q] -= 1
        counts += delta[n+1:n+1+starts]
        yield n, counts


def self_check():
    rng = random.Random(137)
    for n, c in enumerate_counts(800, 96):
        samples = {*range(1, 31), *[rng.randint(1, 800) for _ in range(10)]}
        for m in samples:
            actual = int(c[m-1])
            wanted = reference(m, n)
            if actual != wanted:
                raise AssertionError((m, n, actual, wanted))


def run(starts, lengths, outpath):
    self_check()
    record = []
    worst = []
    for n, c in enumerate_counts(starts, lengths):
        first = int(c.argmin())
        minimum = int(c[first])
        row = [n, minimum, first+1, int(c[0]), int(c[min(n, starts)-1: ].min())]
        record.append(row)
        if n == 1 or minimum < min(x[1] for x in record[max(0,n-6):n-1]):
            worst.append((n, minimum, first+1))
    if outpath:
        with outpath.open("w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["n", "min_count", "first_min_m", "at_m_1", "min_m_ge_min_n_M"])
            w.writerows(record)
    print("Independent checks passed.", "m = 1..%d, n = 1..%d" % (starts, lengths))
    print("Last tested lengths with at most j witnesses:")
    for j in (0, 1, 2, 3, 5, 10, 20, 30, 50, 100):
        print(j, max((r[0] for r in record if r[1] <= j), default=None))
    print("Selected [n, min, first m, count at m=1, min at m>=min(n,M)]:")
    for n in sorted({1, 2, 3, 4, 8, 16, 32, 64, 128, 199, 256, 512, 1024, lengths}):
        if n <= lengths:
            print(record[n-1])
    print("Last decreases:", worst[-8:])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--starts", type=int, default=1000000)
    parser.add_argument("--lengths", type=int, default=1024)
    parser.add_argument("--csv", type=Path)
    a = parser.parse_args()
    run(a.starts, a.lengths, a.csv)
