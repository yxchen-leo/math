"""Test the sufficient modular pattern, without simulating A380494.

The test on the digits and congruence is exact. Its implication for prime
order is asymptotic. A miss is not evidence of an inversion.
"""
from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt
import argparse


def primes_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for a in range(2, isqrt(n) + 1):
        if sieve[a]:
            sieve[a*a::a] = bytes((n - a*a)//a + 1)
    return sieve


@lru_cache(maxsize=512)
def powers(d):
    step = isqrt(d) + 1
    table = {}
    x = 1
    for i in range(step):
        table.setdefault(x, i)
        x = x * 10 % d
        if x == 1:
            return table, 0, 0
    return table, step, pow(x, -1, d)


def find_exponent(d, target, k):
    # If 2 or 5 divides d the target is -1 modulo that prime, so j>0 fails.
    if target == 1:
        return 0
    if gcd(d, 10) != 1 or gcd(target, d) != 1:
        return None
    table, step, inv = powers(d)
    i = 0
    while i < k:
        j = table.get(target)
        if j is not None:
            return i+j if i+j < k else None
        if not step:
            return None
        target = target*inv % d
        i += step
    return None


def candidates(p):
    s = p-1
    # |d - s/2| <= sqrt(s/9), using integer arithmetic throughout.
    rad = isqrt(4*s//9)
    lo = (s-rad+1)//2
    hi = (s+rad)//2
    for d in range(lo+(1-lo)%9, hi+1, 9):
        if d >= 2:
            yield d


def check(p, naive=False):
    s = p-1
    k, r = divmod(s, 9)
    assert k >= 1 and 0 <= r <= 7
    for d in candidates(p):
        target = ((r+2)*pow(10, k, d)-1) % d
        if naive:
            j = next((i for i in range(k) if pow(10, i, d) == target), None)
        else:
            j = find_exponent(d, target, k)
        if j is not None:
            assert 0 <= j < k and pow(10, j, d) == target
            assert d % 9 == 1 and 9*(2*d-s)**2 <= 4*s
            return d, j
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max", type=int, default=100000)
    args = parser.parse_args()
    flags = primes_to(args.max+2)
    groups = defaultdict(lambda: [0, 0, 0, 0])
    examples = {}
    extra = []
    for p in range(113, args.max+1):
        if not flags[p]:
            continue
        hit = check(p)
        if p <= 10000:
            assert hit == check(p, naive=True)
        low = 10**(len(str(p))-1)
        row = groups[low]
        row[0] += 1
        row[1] += int(hit is not None)
        if flags[p+2]:
            row[2] += 1
            row[3] += int(hit is not None)
            if hit is not None:
                examples[low] = (p, p+2, *hit)
            elif p >= 10000:
                extra.append(p)
    print("p_min p_max primes matched twins matched_twins")
    for low, row in sorted(groups.items()):
        print(max(low, 113), min(low*10-1, args.max), *row, flush=True)
    print("Twin examples (p, q, d, j)", list(examples.values()))
    if extra:
        print("First/last unmatched twin starting at p>=10000", extra[0], extra[-1])
    print("These are checks of the modular condition only. No finite order claim.")


if __name__ == "__main__":
    main()
