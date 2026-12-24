"""Verify the five Jacobi certificates for translating the repaired gap."""
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from unit_bridge_certificate import strict_partitions


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def main():
    indices = [26600, 26867, 27001, 27270, 27349]
    q = strict_partitions(max(indices))
    d = 24 * 103 + 1
    assert d == 2473 and all(d % i for i in range(2, isqrt(d) + 1))
    assert q[103] == 570078
    for i in indices:
        part = q[i]
        for prime in (2, 3):
            while part % prime == 0:
                part //= prime
        assert gcd(part, q[103]) == 1
        assert jacobi(-2*d, part) == -1
        print(i, 'Jacobi = -1, seed gcd = 1')


if __name__ == '__main__':
    main()
