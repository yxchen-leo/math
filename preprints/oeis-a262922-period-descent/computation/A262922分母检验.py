"""A262922 H2. Check every initial phase for reduced slope denominators at most 16.

The soundness theorem for the row transitions is A262922Denominator.walk_sound.
Use Python 3.9 or later. No external packages are needed.
"""

from functools import lru_cache
from math import gcd, isqrt


BOUND = 16
MODULUS = 240
STEPS = 70


@lru_cache(maxsize=None)
def divisors(n):
    return tuple(
        factor
        for small in range(1, isqrt(n) + 1)
        if n % small == 0
        for factor in ((small,) if small * small == n else (small, n // small))
    )


def check_parameter(parameter):
    @lru_cache(maxsize=None)
    def survives(steps, modulus_residue, numerator, offset, denominator):
        if steps == 0:
            return True
        if denominator > BOUND or numerator > 6 * denominator:
            return False
        next_residue = (modulus_residue + 1) % MODULUS
        if offset == 0:
            return survives(steps - 1, next_residue, 0, numerator, 1)

        scaled_gcd = gcd(numerator * modulus_residue + offset,
                         denominator * modulus_residue, MODULUS)
        for common in divisors(abs(offset)):
            if modulus_residue % gcd(common, MODULUS):
                continue
            if gcd(denominator * common, MODULUS) != scaled_gcd:
                continue
            if common == 1:
                a = numerator + denominator
                e = offset + denominator * parameter - a
                d = denominator
            else:
                a = numerator
                e = offset - numerator
                d = denominator * common
            reduction = gcd(a, d)
            if e % reduction:
                continue
            if survives(steps - 1, next_residue, a // reduction, e // reduction, d // reduction):
                return True
        return False

    checked = 0
    for constant in range(1, 6 * BOUND + 1):
        if parameter >= 7 and 2 ** (parameter - 7) * constant >= 6 * BOUND:
            continue
        for residue in range(MODULUS):
            if survives(STEPS, residue, 0, constant, 1):
                raise RuntimeError((parameter, constant, residue))
            checked += 1
    survives.cache_clear()
    return checked


if __name__ == "__main__":
    # A reset has positive numerator and denominator at most 16. At R >= 14
    # the dyadic inequality would require 128 <= 2^(R-7)*c < 96.
    total = sum(check_parameter(parameter) for parameter in range(4, 14))
    print(f"{total} starting triples checked; none survives {STEPS} updates.")
