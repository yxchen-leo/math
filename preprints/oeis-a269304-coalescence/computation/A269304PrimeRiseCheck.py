"""Check the prime-cofactor leaf of A269304 up to an inclusive starting bound."""

from array import array
from collections import Counter
from math import isqrt
import sys


def odd_least_factors(bound):
    """For odd n >= 3, entry n//2 is its least prime factor, or 0 for primes."""
    root = isqrt(bound)
    prime = bytearray([1]) * (root + 1)
    for d in range(2, isqrt(root) + 1):
        if prime[d]:
            prime[d*d::d] = bytes((root - d*d) // d + 1)
    word_type = 'H' if root <= 65535 else 'I'
    factors = array(word_type, [0]) * ((bound + 1) // 2)
    for d in range(root if root % 2 else root - 1, 2, -2):
        if prime[d]:
            first = d*d // 2
            count = (len(factors) - 1 - first) // d + 1
            factors[first::d] = array(word_type, [d]) * count
    return factors


def largest_prime_factor(n, factors):
    """Largest prime factor of odd n > 1; use trial division beyond the table."""
    if n // 2 < len(factors):
        while factors[n // 2]:
            n //= factors[n // 2]
        return n
    divisor = 3
    while divisor * divisor <= n:
        while n % divisor == 0:
            n //= divisor
            if n == 1:
                return divisor
        divisor += 2
    return n


def census(bound):
    factors = odd_least_factors(bound)
    counts = Counter()
    longest = []
    for start in range(11, bound + 1, 12):
        small = factors[start // 2]
        if small % 12 != 11:
            continue
        p = start // small
        if p % 12 != 1 or factors[p // 2]:
            continue
        n = start + small + 1
        q = largest_prime_factor(n, factors)
        if q % 12 != 1 or q <= p:
            continue
        orbit = [(start, p), (n, q)]
        while q % 12 == 1:
            n += n // q + 1
            q = largest_prime_factor(n, factors)
            orbit.append((n, q))
        counts[len(orbit) - 1] += 1
        if len(orbit) > len(longest):
            longest = orbit
    return counts, longest


if __name__ == '__main__':
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000
    if bound < 1:
        raise SystemExit('The bound must be positive.')
    counts, longest = census(bound)
    print('Starting bound', bound)
    print('Eligible starts', sum(counts.values()))
    print('First exit index and count', sorted(counts.items()))
    print('First longest orbit as (term, greatest prime)', longest)
