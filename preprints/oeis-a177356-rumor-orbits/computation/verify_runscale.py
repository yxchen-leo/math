"""Finite, reproducible checks of Sections 39-43.

Everything here is integer arithmetic, with no sampling of real orbits.
The asymptotic entropy estimates in the notes are proofs on paper.
"""

from collections import Counter


def step(m, d):
    return 2 * d + (m if d <= 0 else -m)


def orbit(m, d, h):
    for t in range(m, m + h):
        d = step(t, d)
    return d


def sigma(a):
    return sum(i << i for i in range(a.bit_length()) if (a >> i) & 1)


def check_runs(limit):
    cases = transitions = 0
    for n in range(1, limit + 1):
        b = (n + 1).bit_length() + 3
        for x in range(1, n + 1):
            cases += 1
            d = n + 2 - 2 * x
            state = x
            witness = False
            terminated = False
            a = 0
            weight = 0
            for m in range(n + 1, n + 2 * b + 1):
                transitions += 1
                assert abs(d) < m and (d - m) % 2 == 1
                if not terminated:
                    assert d == m + 1 - 2 * state
                state = (2 * state) % m
                terminated |= d == 1
                assert terminated == (state == 0)
                weight = 2 * (weight + a)
                a = 2 * a + 1
                assert (x << (m - n)) == m * a - weight + 1 - d
                a -= int(d > 0)
                if d > 0:
                    witness |= d ** b <= m ** (b - 1)
                    j, w = 0, step(m, d)
                    while w <= 0:
                        j += 1
                        w = step(m + j, w)
                    assert (d + 1) << j <= m + j + 1
                    assert (d + 1) << (j + 1) > m + j + 2
                    top = 0
                    while 1 << (top + 2) <= m + top + 2:
                        top += 1
                    assert (d == 1) == (m % 2 == 0 and j >= top)
                d = step(m, d)
            assert witness
    return cases, transitions


def check_collisions(top):
    maxima = []
    for k in range(top + 1):
        n = 1 << k
        weights = [sigma(w) for w in range(n)]
        rows = [0] * n
        mx = 0
        for u in range(n):
            values = [(u * w - weights[w]) % n for w in range(n)]
            count = Counter(values)
            mx = max(mx, max(count.values()))
            for w, val in enumerate(values):
                rows[w] += count[val]
        assert all(2 * r == (k + 2) * n for r in rows)
        maxima.append(mx)
    return maxima


def check_low_bits(a):
    n = 1 << a
    d = orbit(2, 1, n - 1)
    # W starts with the symbol at the current time as the least significant bit.
    w, checks = 0, 0
    for m in range(n + 1, 2 * n + 1):
        w = (2 * w + int(d <= 0)) % n
        for k in range(1, min(a, m - n) + 1):
            v = (w | 1) % (1 << k)
            assert (m * v - sigma(v) + 1 - d) % (1 << k) == 0
            checks += 1
        d = step(m, d)
    return checks


def check_backward():
    hits = checks = 0
    for k in range(9):
        for p in (1, 2, 3, 4, 7):
            period = p << k
            for q in (1, 2, 3):
                n = period * q
                for s in range(9):
                    for d in range(-20, 21):
                        values = {abs(orbit(s, e, k))
                                  for e in range(-s, s + 1) if (e - d) % p == 0}
                        y = orbit(n + s, d, k)
                        for z in range(-s - k, s + k + 1):
                            checks += 1
                            if (z - y) % period == 0:
                                hits += 1
                                assert abs(z) in values
    return hits, checks


def unit_indices(upper):
    d, r = 0, 0
    answer = []
    for m in range(upper + 1):
        assert abs(d) == r
        if r == 1:
            answer.append(m)
        r, d = abs(m - 2 * r), step(m, d)
    return answer


def check_fibres(n):
    # The sets of seeds reaching 1 or a square root window during two log blocks.
    horizon = 2 * (n.bit_length() - 1)
    unit = square_root = 0
    for x in range(1, n + 1):
        d, one, small = n + 2 - 2 * x, False, False
        for m in range(n + 1, n + horizon + 1):
            one |= d == 1
            small |= 0 < d and d * d <= m
            d = step(m, d)
        assert not one or small
        unit += one
        square_root += small
    return n, horizon, unit, square_root


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print("seeds, positions", check_runs(200))
    print("maximum fibres k=0..11", check_collisions(11))
    print("low word checks", check_low_bits(13))
    print("compatible projections, total", check_backward())
    print("unit indices through 12000000", unit_indices(12_000_000))
    print("n, horizon, hit 1, enter square root window")
    for power in range(6, 17, 2):
        print(*check_fibres(1 << power))
