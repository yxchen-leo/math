"""Finite checks of OEIS A377027. Uses only the Python standard library.

Run python verify.py to check a normalized digest of the first 10000 terms
against https://oeis.org/A377027/b377027.txt as retrieved on 2026-12-13.
An optional positional path to the original b-file enables direct comparison.
"""

from array import array
from hashlib import sha256
from pathlib import Path
import argparse


OEIS_DIGEST = "34eb66b63c4052c59a5622bfc8d67fb403ba996905d6bdb6dd45dba95b07faba"


def require(test, message):
    if not test:
        raise ValueError(message)


def generate(limit):
    a = array("I", [0, 1])
    counts = array("I", [0]) * (limit + 1)
    resets = []
    distinct = 0
    repeated = 0
    print("N          ones   resets   distinct   repeated   >=3   >=10")
    for i in range(1, limit + 1):
        v = a[i]
        counts[v] += 1
        k = counts[v]
        distinct += k == 1
        repeated += k == 2
        if i in {100, 1000, 10000, 100000, limit}:
            # A reset is counted at the output index, before the next update.
            print(f"{i:7d} {counts[1]:7d} {len(resets):8d} {distinct:10d} "
                  f"{repeated:10d} {sum(c >= 3 for c in counts):5d} "
                  f"{sum(c >= 10 for c in counts):6d}")
            require(i <= 424960 * i.bit_length() ** 3 * repeated, f"prefix {i}")
            require(counts[1] + 2 <= 24 * i.bit_length() * repeated, f"ones {i}")
        if i == limit:
            break
        if k == 1:
            a.append(a[v])
        elif k * v < i + 1:
            a.append(k * v)
        else:
            resets.append(i + 1)
            a.append(1)
    return a, resets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path)
    args = parser.parse_args()
    a, resets = generate(1_000_000)
    require(resets[:5] == [32, 35, 40, 52, 65], "reset convention")
    data = "".join(f"{i} {a[i]}\n" for i in range(1, 10001)).encode("ascii")
    require(sha256(data).hexdigest() == OEIS_DIGEST, "OEIS digest mismatch")
    print("First five reset indices:", resets[:5])
    print("First 10000 terms match the OEIS digest.")
    if args.table:
        rows = (s.split() for s in args.table.read_text(encoding="utf-8-sig").splitlines()
                if s.strip() and not s.lstrip().startswith("#"))
        ref = {int(i): int(v) for i, v in rows}
        for i in range(1, 10001):
            require(ref.get(i) == a[i], f"OEIS mismatch at {i}")
        print("All 10000 terms also match the supplied b-file individually.")


if __name__ == "__main__":
    main()
