"""Finite necessary conditions for a cycle of short A262922 excursions."""

from argparse import ArgumentParser
from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt


@lru_cache(maxsize=8192)
def divisors(n):
    """Positive divisors of a positive integer, in increasing order."""
    assert n > 0
    small = [g for g in range(1, isqrt(n) + 1) if n % g == 0]
    return small + [n // g for g in reversed(small) if g * g != n]


def combine(left, right):
    a, m = left
    b, n = right
    overlap = gcd(m, n)
    if (b - a) % overlap:
        return None
    stride = n // overlap
    t = (b - a) // overlap * pow(m // overlap, -1, stride) % stride
    return a + m * t, m * stride


def candidates(r, R, use_reduced=True, align=False):
    """All run lengths and divisors allowed by alignment at the final modulus."""
    for runs in product(range(4), repeat=r + 1):
        if runs[0] == 0:
            continue
        d = r + sum(runs)

        # Starting constant = sum of (d-j-R)*product_of_earlier_divisors
        # over additions j. Bound each unchosen divisor below by 2 whenever
        # its suffix coefficient is nonpositive. None is an unbounded estimate.
        contributions = []
        j = 0
        for length in runs:
            contributions.append(sum(d - n - R for n in range(j, j + length)))
            j += length + 1
        upper = contributions.copy()
        for block in reversed(range(r)):
            tail = upper[block + 1]
            upper[block] = None if tail is None or tail > 0 else contributions[block] + 2 * tail
        if upper[0] is not None and upper[0] <= 0:
            continue

        def extend(block, num, den, mass, scale, earned, word, phase):
            length = runs[block]
            word += (1,) * length
            num += length * den
            mass += length * scale
            earned += scale * contributions[block]
            if block == r:
                if earned > 0:
                    yield word, Fraction(num, den)
                return
            tail = upper[block + 1]
            if tail is not None and tail <= 0 and earned + 2 * scale * tail <= 0:
                return
            gap = d - len(word)
            bound = (num if use_reduced else mass) * gap
            for g in divisors(bound)[1:]:
                if tail is not None and tail < 0 and earned + scale * g * tail <= 0:
                    break
                cancel = gcd(num, g)
                next_den = den * (g // cancel)
                next_phase = phase
                if align:
                    next_phase = combine(phase, (gap, g))
                    if next_phase is None:
                        continue
                    next_phase = combine(next_phase, (0, next_den))
                    if next_phase is None:
                        continue
                yield from extend(block + 1, num // cancel, next_den,
                                  mass, scale * g, earned, word + (g,), next_phase)

        yield from extend(0, 0, 1, 0, 1, 0, (), (0, 1))


def end_phase(word, D):
    """Solve D*h = d-j (mod g) simultaneously for the ordinary divisions."""
    residue, period = 0, 1
    for j, g in enumerate(word):
        if g == 1:
            continue
        gap = len(word) - j
        common = gcd(D, g)
        if gap % common:
            return None
        q = g // common
        required = gap // common * pow(D // common, -1, q) % q
        combined = combine((residue, period), (required, q))
        if combined is None:
            return None
        residue, period = combined
    return residue, period


def excursion_edges(word, terminal, R, modulus, align, allowed_values):
    """Project a genuine excursion onto (starting flat value, clock residue)."""
    d = len(word)
    # At row j, value = slope[j] * (starting modulus + d) + offset[j].
    offsets = [0] * (d + 1)
    for j in reversed(range(d)):
        g = word[j]
        offsets[j] = offsets[j + 1] + d - j - R if g == 1 else g * offsets[j + 1]
    if offsets[0] <= 0 or (allowed_values is not None and
                            (offsets[0] not in allowed_values or terminal.numerator not in allowed_values)):
        return
    D = terminal.denominator
    phase = end_phase(word, D) if align else (0, 1)
    if phase is None:
        return
    scaled = []
    coefficient = 0
    for g in word:
        scaled.append(coefficient)
        if g == 1:
            coefficient += D
        else:
            assert coefficient % g == 0
            coefficient //= g
    assert coefficient == terminal.numerator
    if align and any(scaled[j] * (d - j) + D * offsets[j] == 0 for j in range(d)):
        # An already proportional positive row forces an immediate reset.
        return
    step = gcd(phase[1], modulus)
    for h in range(phase[0] % step, modulus, step):
        end_clock = D * h
        for j, g in enumerate(word):
            row_value = scaled[j] * h + offsets[j]
            row_clock = end_clock - d + j
            if gcd(g, modulus) != gcd(gcd(row_value, row_clock), modulus):
                break
        else:
            yield ((offsets[0], (end_clock - d) % modulus),
                   (terminal.numerator, (end_clock + 1) % modulus))


def graph(R, limit, modulus, use_reduced, align=False, previous=None):
    excursions = set()
    allowed_values = None if previous is None else {c for c, _ in previous[1]}

    def allowed(state):
        return previous is None or (state[0], state[1] % previous[0]) in previous[1]

    for r in range(limit + 1):
        if r + 2 < R:
            continue
        for word, terminal in candidates(r, R, use_reduced, align):
            if allowed_values is not None and terminal.numerator not in allowed_values:
                continue
            for a, b in excursion_edges(word, terminal, R, modulus, align, allowed_values):
                if allowed(a) and allowed(b):
                    excursions.add((a, b))

    # Between two excursions a flat value can undergo several ordinary divisions.
    edges = set(excursions)
    pending = [end for _, end in excursions]
    expanded = set()
    while pending:
        state = pending.pop()
        if state in expanded:
            continue
        expanded.add(state)
        c, clock = state
        for g in divisors(c)[1:]:
            if gcd(g, modulus) == gcd(gcd(c, clock), modulus):
                target = (c // g, (clock + 1) % modulus)
                if not allowed(target):
                    continue
                edges.add((state, target))
                pending.append(target)
    return excursions, edges


def inspect_graph(edges):
    successors = defaultdict(set)
    indegree = defaultdict(int)
    for start, end in edges:
        successors[start].add(end)
        indegree.setdefault(start, 0)
        indegree[end] += 1
    pending = deque(s for s in indegree if indegree[s] == 0)
    depth = dict.fromkeys(indegree, 0)
    visited = 0
    while pending:
        start = pending.popleft()
        visited += 1
        for end in successors[start]:
            depth[end] = max(depth[end], depth[start] + 1)
            indegree[end] -= 1
            if indegree[end] == 0:
                pending.append(end)
    residue = {s for s, degree in indegree.items() if degree > 0}
    return len(indegree), len(edges), visited, max(depth.values(), default=0), residue


def verify(limit, moduli, cross_check, align):
    excluded = True
    for R in range(4, limit + 3):
        previous = None
        for modulus in moduli:
            assert previous is None or modulus % previous[0] == 0
            local, edges = graph(R, limit, modulus, True, align, previous)
            searches = [('reduced', local, edges)]
            if cross_check:
                local_raw, edges_raw = graph(R, limit, modulus, False, align, previous)
                assert local <= local_raw and edges <= edges_raw
                searches.append(('unreduced', local_raw, edges_raw))
            for method, loc, arc in searches:
                vertices, count, visited, longest, residue = inspect_graph(arc)
                suffix = f'longest path {longest}' if not residue else f'{len(residue)} vertices left'
                print(f'R={R} Q={modulus} {method}: {len(loc)} excursion edges, {vertices} vertices, '
                      f'{count} edges, {visited} topologically sorted, {suffix}', flush=True)
            if not residue:
                break
            _, _, _, _, reverse_residue = inspect_graph({(b, a) for a, b in arc})
            previous = modulus, residue & reverse_residue
            print(f'States retained for refinement: {len(previous[1])}', flush=True)
        else:
            excluded = False
            print(f'No exclusion for R={R} at these moduli.', flush=True)
    return excluded


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=3)
    parser.add_argument('--modulus', type=int, default=24)
    parser.add_argument('--refine', type=int, nargs='*', default=[])
    parser.add_argument('--cross-check', action='store_true')
    parser.add_argument('--align', action='store_true', help='also impose the simultaneous divisor congruences')
    args = parser.parse_args()
    if not verify(args.limit, [args.modulus, *args.refine], args.cross_check, args.align):
        raise SystemExit(1)
