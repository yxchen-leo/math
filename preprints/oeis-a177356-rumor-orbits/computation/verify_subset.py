"""Exact checks of the finite subset identities in sections 23 through 25.

Run with Python 3. No external dependencies. These finite tests do not
prove the assertion for unbounded n and x.
"""

from collections import Counter
from math import comb


def unrestricted(n, x, end):
    """List the words ending at each M. A word is an integer bit mask.
    A prefix of a finite representation before its last digit has an
    integral remainder between 1 and m+1, by the geometric tail formula.
    """
    result, centers = {}, {}
    states = [(x, 0)]
    for m in range(n + 1, end + 1):
        nxt, exits = [], []
        for v, word in states:
            for bit in (0, 1):
                w = 2 * v - m * bit
                b = 2 * word + bit
                if w == 0:
                    assert bit
                    exits.append(b)
                elif 0 < w <= m + 1:
                    nxt.append((w, b))
        if exits:
            result[m] = exits
        if any(w == 1 for w, _ in nxt):
            centers[m] = sum(w == 1 for w, _ in nxt)
        states = nxt
    return result, centers


def direct_polynomials(n, length):
    """Generate every subset, without pruning, by the costs of its digits."""
    all_costs = [0]
    for k in range(1, length + 1):
        zero = [2 * c for c in all_costs]
        one = [c + n + k for c in zero]
        yield n + k, Counter(one)
        all_costs = zero + one


def check_coefficients():
    checked = 0
    for n in range(4, 17):
        length = 18 if n == 6 else 15
        rows = {x: unrestricted(n, x, n + length) for x in range(1, n + 2)}
        for m, poly in direct_polynomials(n, length):
            for x in rows:
                target = x << (m - n)
                a, b = rows[x]
                assert poly[target] == len(a.get(m, ()))
                assert poly[target - 1] == b.get(m, 0)
                assert poly[target - 2] == len(rows[n + 2 - x][0].get(m, ()))
                assert abs(poly[target] - poly[target - 2]) <= 1
                checked += 1
    return checked


def check_family(n, end):
    rows = {x: unrestricted(n, x, end) for x in range(1, n + 2)}
    candidate = sorted({i for _, c in rows.values() for i in c})
    # Delta is computed by reflecting the optional bits of P.
    def delta(x, m):
        return len(rows[x][0].get(m, ())) - len(rows[n + 2 - x][0].get(m, ()))

    for x in rows:
        for m in range(n + 1, end + 1):
            assert abs(delta(x, m)) <= 1
    valid = {(x, m) for x in rows for m in range(n + 1, end + 1) if delta(x, m) > 0}
    return rows, candidate, valid


def check_counts(limit=64, end=256):
    tables = {i: check_family(i, end) for i in range(4, end)}
    count = nonempty = repaired = obstructed = 0
    for n in range(4, limit + 1):
        rows, candidate, positive = tables[n]
        for x in range(1, n + 1):
            exits, ones = rows[x]
            first_safe = first_zero = None
            state = x
            for m in range(n + 1, end + 1):
                count += 1
                state = 2 * state % m
                if state == 0 and first_zero is None:
                    first_zero = m
                expected = int((x, m) in positive)
                expected += sum((1, m) in tables[j][2] for j in ones if j < m)
                words = exits.get(m, ())
                if not words:
                    assert not expected
                    continue
                nonempty += 1
                branch = [j for j in ones if j < m]
                hist = Counter()
                for w in words:
                    # Direct check of B by looking for the forbidden runs.
                    bad = []
                    for j in candidate:
                        r = j.bit_length() - 1
                        if j + r > m or (w >> (m - j)) & 1:
                            continue
                        if (w >> (m - j - r)) & ((1 << r) - 1) == (1 << r) - 1:
                            bad.append(j)
                    assert bad == [j for j in branch if not (w >> (m - j)) & 1]
                    hist[len(bad)] += 1
                shift = int(bool(branch) and not (words[0] >> (m - branch[-1])) & 1)
                degree = max(0, len(branch) - 1)
                assert hist == {i + shift: comb(degree, i) for i in range(degree + 1)}
                assert hist[0] == expected <= 1
                if expected and first_safe is None:
                    first_safe = m
                repaired += int(len(words) > 1 and expected == 1)
                obstructed += int(not expected)
            assert first_safe == first_zero
    return count, nonempty, repaired, obstructed


def check_periodic():
    checked = 0
    for q in range(1, 40, 2):
        for p in range(1, q + 1):
            r, cost, val = p, 0, 0
            for k in range(1, 121):
                digit = int(2 * r > q)
                val = 2 * val + digit
                cost = 2 * cost + k * digit
                r = 2 * r - q * digit
                if r != p or cost % p:
                    continue
                t = cost // p
                n, x = q * t, p * t
                assert (x << k) == n * val + cost
                z = x
                for j in range(k):
                    a, z = divmod(2 * z, n + j + 1)
                    assert a == (val >> (k - j - 1)) & 1
                assert z == 0
                checked += 1
    return checked


if __name__ == "__main__":
    print("Direct coefficient tests", check_coefficients())
    print("Triples, nonempty, repairable multiple, obstructed", check_counts())
    print("Periodic constructions", check_periodic())
