"""Independent comparisons, including literal permutations on up to 9 letters."""
from regular import counts, by_subsets, strip, strip_coefficients, by_cycles
from itertools import permutations
from math import comb, factorial
import csv
from pathlib import Path


def direct(n):
    # A permutation is a tuple of images, not an insertion code.
    exact = [[0] * (n + 1) for _ in range(n + 2)]
    circle = [0] * (n + 2)
    for p in permutations(range(n)):
        mask = (1 << n) - 1
        shortest = around = n + 1
        cycles = 0
        while mask:
            i = (mask & -mask).bit_length() - 1
            block = []
            while mask & (1 << i):
                mask ^= 1 << i
                block.append(i)
                i = p[i]
            cycles += 1
            if len(block) > 1:
                block.sort()
                shortest = min(shortest, min(b-a for a, b in zip(block, block[1:])))
                around = min(around, shortest, n + block[0] - block[-1])
        exact[shortest][cycles] += 1
        circle[around] += 1
    for d in range(n, 0, -1):
        exact[d] = [x + y for x, y in zip(exact[d], exact[d+1])]
        circle[d] += circle[d+1]
    return exact, circle


def main(save=False):
    if not __debug__:
        raise ValueError("use Python without -O to retain assertions")
    for n in range(10):
        exact, circle = direct(n)
        for d in range(1, n + 2):
            assert by_cycles(n, d) == exact[d], (n, d)
            assert by_subsets(n, d, cyclic=True) == circle[d], (n, d, "circle")
            for w in (-1, 1, 2):
                assert counts(n, d, w)[-1] == sum(x * w**k for k, x in enumerate(exact[d]))
    print("Literal permutations through n=9 (linear, cyclic, cycle counts) OK")
    tab = {}
    for d in range(1, 24):
        vals = counts(23, d)
        for n, v in enumerate(vals):
            if n <= 3*d:
                assert strip(n, d) == v, (n, d)
            if d <= n:
                tab[n, d] = v
            if n <= 14:
                assert by_subsets(n, d) == v, (n, d)
    for n in range(1, 24):
        assert tab[n, 1] == factorial(n)
        assert tab[n, n] == 1
        assert all(tab[n, d] >= tab[n, d + 1] for d in range(1, n))
    print("Whole-cycle subset recurrence through n=14 and Bell strip through n=23 OK")
    for r in range(13):
        c = strip_coefficients(r) + (0,)*3
        assert c[:4] == (1, 0, comb(r+2, 3), -2*comb(r+2, 4))
        assert sum(c) == 2**r
    # Independently published values for exact minimum distance 1 (OEIS A276975).
    col1 = (1, 4, 19, 103, 651, 4702, 38413, 350559, 3539511)
    assert [factorial(n)-tab[n, 2] for n in range(2, 11)] == list(col1)
    print("Polynomial identities through r=12 and OEIS A276975 n=2..10 OK")
    if save:
        def store(name, header, data):
            with Path(__file__).with_name(name).open("w", encoding="utf8", newline="") as file:
                w = csv.writer(file, lineterminator="\n")
                w.writerow(header)
                w.writerows(data)

        store("triangle.csv", ["n", "d", "at_least_d", "exact_d_identity_at_n"],
              ((i, j, v, v-tab.get((i, j+1), 0)) for (i, j), v in sorted(tab.items())))
        store("bell_coefficients.csv", ["r", "j", "coefficient_of_B_m_minus_j"],
              ((r, j, v) for r in range(13) for j, v in enumerate(strip_coefficients(r))))


if __name__ == "__main__":
    import sys
    main("--save" in sys.argv)
