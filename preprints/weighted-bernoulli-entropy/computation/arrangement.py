"""Enumerate all equality patterns of real weighted subset sums, up to order.

Only integer arithmetic. The order of restriction is arbitrary but fixed.
A state describes the relative interior of a linear flat in the orthant
of successive weight gaps. Nonzero values of all unrestricted forms are
generic at its interior points. See the proof in README.md.
"""
import argparse
import json
from collections import Counter
from itertools import accumulate, product
from math import gcd, comb, lcm
from pathlib import Path
import time


def compositions(m):
    if m == 0:
        yield ()
    for a in range(1, m + 1):
        for b in compositions(m-a):
            yield (a, *b)


def normalized(h):
    # A row must take both signs on the current rays to cut the interior.
    if min(h) >= 0 or max(h) <= 0:
        return None
    a = gcd(*h)
    if next(v for v in h if v) < 0:
        a = -a
    if a == 1:
        return h
    return tuple(v // a for v in h)


def initial(c):
    rows = set()
    for r in product(*(range(-k, k+1) for k in c)):
        # w_j = d_1 + ... + d_j, so a difference of subset sums
        # with coefficients r gives suffix-sums as coefficients in d.
        h = normalized(tuple(accumulate(r[::-1]))[::-1])
        if h is not None:
            rows.add(h)
    return sorted(rows, key=lambda r: (sum(map(abs, r)), r))


def support(x):
    return sum(1 << i for i, v in enumerate(x) if v)


def cut(rays, h):
    """Extreme rays and linear combinations giving them in old coordinates."""
    positive = [i for i, a in enumerate(h) if a > 0]
    negative = [j for j, a in enumerate(h) if a < 0]
    candidates = {}
    for i, a in enumerate(h):
        if a == 0:
            candidates[rays[i]] = (i, i, 1, 0, 1)
    for i in positive:
        for j in negative:
            b, a = -h[j], h[i]
            r = tuple(b*x + a*y for x, y in zip(rays[i], rays[j]))
            g = gcd(*r)
            candidates[tuple(t//g for t in r)] = (i, j, b, a, g)
    all_coords = (1 << len(rays[0])) - 1
    masks = {r: support(r) for r in candidates}
    chosen = []
    found = 0
    for r in sorted(masks, key=lambda v: masks[v].bit_count()):
        here = masks[r]
        if any((masks[u] & here) == masks[u] for u in chosen):
            continue
        found |= here
        chosen.append(r)
    if found != all_coords:
        return None
    return chosen, [candidates[r] for r in chosen]


def flats(c, *, check=False):
    """One tuple of integer rays per attainable equality class."""
    d = len(c)
    units = [tuple(int(i == j) for j in range(d)) for i in range(d)]
    rows = initial(c)

    def visit(rays, forms, threshold, depth):
        yield rays, depth
        for j in range(threshold, len(forms)):
            result = cut(rays, forms[j])
            if result is None:
                continue
            new_rays, changes = result
            if len(new_rays) == 1:
                yield new_rays, depth + 1
                continue
            # After row normalization these forms need not be integral
            # on primitive new rays. Clear a common denominator first.
            denominator = lcm(*(x[4] for x in changes))
            changes = [(l,r,b*denominator,a*denominator,g)
                       for l,r,b,a,g in changes]
            seen, child, bound = set(), [], 0
            for k, h in enumerate(forms):
                if k == j:
                    continue
                new = tuple((b*h[l]+a*h[r])//g for l, r, b, a, g in changes)
                if check:
                    assert all((b*h[l]+a*h[r]) % g == 0 for l, r, b, a, g in changes)
                    assert any(new)
                u = normalized(new)
                if u is None or u in seen:
                    continue
                seen.add(u)
                child.append(u)
                if k < j:
                    bound += 1
            yield from visit(new_rays, child, bound, depth + 1)

    yield from visit(units, rows, 0, 0)


def integral_weights(c, rays):
    """Choose a positive integer weight list with exactly this kernel on the cube."""
    # No carry is possible in any subset sum, including the largest.
    base = 1 + sum(c) * max(sum(r) for r in rays)
    val = 0
    w = []
    for count, digits in zip(c, zip(*rays)):
        gap = 0
        for digit in digits:
            gap = gap * base + digit
        val += gap
        w.extend([val] * count)
    return tuple(w)


def spectrum(w):
    """The sorted list of coefficient vectors for the nonempty fibers."""
    # A bit at position d in the code of a subset indicates its size.
    # Use slots wide enough that counting cannot overflow.
    m = len(w)
    bits = m + 1
    entries = [(0, 1)]
    for a in w:
        entries += [(s+a, v << bits) for s, v in entries]
    sums = {}
    for s, v in entries:
        sums[s] = sums.get(s, 0) + v
    return tuple(sorted(sums.values()))


def decode(code, m):
    b = m+1
    mask = (1 << b) - 1
    return tuple((code >> (b*j)) & mask for j in range(b))


def signature(w):
    """Canonical collision partition, used only in the small validation runs."""
    x = [0]
    for a in w:
        x += [v+a for v in x]
    seen = {}
    return tuple(seen.setdefault(s, len(seen)) for s in x)


def inventory(m, detailed=False, check=False):
    start = time.monotonic()
    counts = Counter()
    witnesses = {}
    partitions = set()
    for c in compositions(m):
        t = 0
        for rays, depth in flats(c, check=check):
            counts[m-len(c)+depth] += 1
            t += 1
            w = integral_weights(c, rays)
            spec = spectrum(w)
            if check:
                assert all(a > 0 for a in w)
                assert all(a <= b for a,b in zip(w,w[1:]))
                key = signature(w)
                assert key not in partitions
                partitions.add(key)
                assert sum(spec) == sum(comb(m,k) << ((m+1)*k) for k in range(m+1))
            if spec not in witnesses or w[-1] < witnesses[spec][-1]:
                witnesses[spec] = w
        if detailed:
            print(c, t, len(witnesses), round(time.monotonic()-start, 2), flush=True)
    print('m',m,'flats',sum(counts.values()),'by rank',sorted(counts.items()),
          'histograms',len(witnesses),'seconds',round(time.monotonic()-start,2),flush=True)
    return witnesses, counts


def dump(witnesses, counts, path):
    with path.open('w',encoding='ascii',newline='\n') as f:
        print(json.dumps(dict(sorted(counts.items()))),file=f)
        for spec in sorted(witnesses):
            print(' '.join(map(str,witnesses[spec])), file=f)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("m",type=int)
    cli.add_argument("--check",action="store_true")
    cli.add_argument("--detail",action="store_true")
    cli.add_argument("--save",type=Path)
    args = cli.parse_args()
    assert args.m >= 1
    W, C = inventory(args.m, args.detail, args.check)
    if args.save:
        dump(W,C,args.save)
