"""Retrograde check using actual positions, without quotient reductions.

A position is an unordered multiset. It is encoded by the multiplicity of
each heap size, with fixed-width fields wide enough to avoid carries.
No outcome formula is used to propagate the game tree.
"""
import argparse
import csv
from pathlib import Path

CODES = ("552", "553", "734", "735")


def moves(maximum, unit, code):
    result = [[]]
    for h in range(1, maximum+1):
        out = set()
        for take, digit in enumerate(map(int, code), 1):
            k = h - take
            if k == 0 and digit & 1:
                out.add(0)
            if k > 0 and digit & 2:
                out.add(unit[k])
            if digit & 4:
                for i in range(1, k//2+1):
                    out.add(unit[i]+unit[k-i])
        if not out:
            raise AssertionError((code, h, "nonempty heap with no move"))
        result.append(tuple(x-unit[h] for x in sorted(out)))
    return result


def positions(n, unit):
    # Generate partitions in decreasing order.
    path = []

    def walk(rem, bound, key):
        if not rem:
            yield key, path
        else:
            for h in range(min(rem, bound), 0, -1):
                path.append(h)
                yield from walk(rem-h, h, key+unit[h])
                path.pop()
    yield from walk(n, n, 0)


def expected55(s):
    b = sum(h%6 in (4, 5, 0) for h in s)
    w = sum(1 if h in (9, 13, 15) else 2
            for h in s if h%6 in (1, 2, 3) and h > 8)
    if not b and not w:
        return len(s) % 2 == 1
    return b % 2 == 0 and len(s) % 2 == 0 and (b > 0 or w >= 2)


def expected73(s):
    f = sum(h//2 for h in s)
    l = max((h//2 for h in s if h % 2), default=0)
    if not f:
        return sum(s) % 2 == 1
    return sum(s) % 2 == 0 and (f % 2 == int(2*l > f+1))


def check(maximum):
    if maximum < 1:
        raise ValueError("maximum must be positive")
    bits = maximum.bit_length()
    unit = [0] + [1 << (bits*(i-1)) for i in range(1, maximum+1)]
    recurrence = [moves(maximum, unit, code) for code in CODES]
    # The empty position is winning under the misere rule.
    losing = [set() for _ in CODES]
    yield 0, 1, 0, 0, 0, 0
    for n in range(1, maximum+1):
        total = 0
        losses = [0]*len(CODES)
        for key, s in positions(n, unit):
            total += 1
            heaps = tuple(dict.fromkeys(s))
            predictions = expected55(s), expected73(s)
            for game, options in enumerate(recurrence):
                prev = losing[game]
                value = not any(key+change in prev for h in heaps for change in options[h])
                if value != predictions[game//2]:
                    raise AssertionError((CODES[game], list(s), "direct losing", value))
                if value:
                    prev.add(key)
                    losses[game] += 1
        yield (n, total, *losses)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum", type=int, nargs="?", default=44)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    rows = list(check(args.maximum))
    print("position counts", sum(r[1] for r in rows), "per game, through", args.maximum)
    print("losing counts", [sum(r[k] for r in rows) for k in range(2, 6)])
    if args.save:
        with Path(__file__).with_name("positions.csv").open("w", newline="", encoding="utf8") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["tokens", "positions"]+["losing_"+i for i in CODES])
            w.writerows(rows)
