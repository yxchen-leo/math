"""Search for a mixed A262922 period using exact gcd tests on affine rows."""
import argparse
from math import gcd


def supported(x, allowed):
    """Whether every prime divisor of the positive x divides allowed."""
    while x > 1:
        shared = gcd(x, allowed)
        if shared == 1:
            return False
        x //= shared
    return True


def run(period, parameter, first_modulus, constant):
    """Use (value, increment) for the whole row value + k*increment."""
    value, increment = constant, 0
    for distance in range(period):
        modulus = first_modulus + distance
        det = period * value - increment * modulus
        if det == 0:
            # All moduli exceed the period, so the gcd exceeds one here.
            value, increment = increment // gcd(increment, period), 0
            continue
        divisor = gcd(value, modulus)
        if period % divisor or increment % divisor:
            return distance, False
        # Divide out the gcd at k=0. The two rows now start coprime.
        coeff = gcd(period // divisor, increment // divisor)
        if not supported(abs(det) // (divisor * divisor), coeff):
            return distance, False
        if divisor > 1:
            value //= divisor
            increment //= divisor
        else:
            value += modulus + parameter
            increment += period
    return period, (value, increment) == (constant, 0)


def scan(limit):
    starts, full, max_steps, longest = 0, 0, 0, None
    for period in range(8, limit + 1, 2):
        if (period & (period - 1)) == 0:
            continue
        # A flat exit has c <= 6*T and both c and c+R-1 are T-smooth.
        smooth = [supported(x, period) for x in range(1, 7 * period + 1)]
        cs = [c for c in range(1, 6 * period + 1) if smooth[c - 1]]
        for c in cs:
            residues = [m for m in range(period + 1, 2 * period + 1) if gcd(c, m) == 1]
            for parameter in range(4, period - 2):
                if not smooth[c + parameter - 2]:
                    continue
                for m in residues:
                    starts += 1
                    steps, closed = run(period, parameter, m, c)
                    if steps > max_steps:
                        max_steps, longest = steps, (period, parameter, m, c)
                    if steps == period:
                        full += 1
                        print("full word", (period, parameter, m, c), "closed", closed, flush=True)
                    if closed:
                        print("closed", period, parameter, m, c, flush=True)
    print(f"T<={limit}: {starts} starts after filters, {full} full words, "
          f"longest prefix {max_steps} at (T,R,m,c)={longest}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int)
    scan(parser.parse_args().limit)
