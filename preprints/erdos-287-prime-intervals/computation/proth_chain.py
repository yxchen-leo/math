"""Find and verify a finite covering chain for the prime variant of Erdos 287.

Each record certifies the pair q = k*2**b + 1, p = 2*q-1 by Proth's
theorem.  For positive integers N, the pair covers q <= N <= 2*q-1.
All arithmetic in the verifier is exact and uses only Python's standard
library. The presieve and choice of bases affect search speed only.

Run "python proth_chain.py" to verify the supplied CSV. To reconstruct it
under another name, run "python proth_chain.py --generate --csv new.csv".
"""
import argparse
import csv
from math import isqrt
from pathlib import Path
import time


HEADER = ("b", "k", "a_q", "a_p")
FIRST = (13, 39, 23, 5)
DEFAULT_CSV = Path(__file__).with_name("chain.csv")


def proth_check(b, k, base):
    """Independent of witness selection. Raise to k, then square b-1 times.

    For every prime factor r of n, reaching -1 implies that the order
    of base mod r is divisible by 2**b. Thus r >= 2**b + 1 > sqrt(n).
    """
    n = k * 2**b + 1
    if not (b >= 1 and 0 < k < 2**b and k % 2 and 1 < base < n):
        return False
    value = 1
    for bit in bin(k)[2:]:
        value = value * value % n
        if bit == "1":
            value = value * base % n
    for _ in range(b - 1):
        value = value * value % n
    return value == n - 1


def verify(path, digits):
    """Check each certificate and the absence of holes between intervals."""
    previous = 0
    rows = 0
    with path.open(newline="", encoding="ascii") as f:
        reader = csv.reader(f)
        if tuple(next(reader)) != HEADER:
            raise ValueError("bad CSV header")
        for line, row in enumerate(reader, 2):
            b, k, a, c = map(int, row)
            if not (proth_check(b, k, a) and proth_check(b+1, k, c)):
                raise ValueError(f"row {line}: invalid Proth certificate")
            q = k * 2**b + 1
            if not previous:
                first = q
                if q != 319489:
                    raise ValueError(f"row {line}: unexpected first q")
            elif not previous < q <= 2*previous:
                raise ValueError(f"row {line}: gap or nonincreasing q")
            previous = q
            rows += 1
    if previous < 10**digits:
        raise ValueError(f"last q below 10^{digits}")
    print(f"Verified {rows} rows. All integers N from {first} through {2*previous-1} covered.")


def primes_to(limit):
    ok = bytearray(b"\1") * (limit+1)
    for r in range(2, isqrt(limit)+1):
        if ok[r]:
            ok[r*r::r] = bytes((limit-r*r)//r+1)
    return [r for r in range(2, limit+1) if ok[r]]


PRIMES = primes_to(8192)
BASES = [(r, {i*i % r for i in range(r)}) for r in PRIMES if 5 <= r < 200]


def witness(n):
    # n == 1 mod 4. For prime n, quadratic reciprocity identifies
    # nonresidue bases cheaply. For any n the final test itself is exact.
    for r, squares in BASES:
        if n % r not in squares:
            return r if pow(r, n//2, n) == n-1 else None
    return None


def find_in_range(lo, hi, b):
    """Search lo < q <= hi at exponent b, taking the largest success."""
    # Both q and 2q-1 must avoid 3, so k = 6*j+3 for b >= 1.
    top = (min((hi-1) >> b, (1 << b)-1)-3)//6
    low = max(0, (((lo-1) >> b) + 3)//6)
    if top < low:
        return None
    # The i-th candidate q equals q0 - i*stride. For each small
    # prime r>3, mark the two progressions making q or 2q-1 divisible.
    k0 = 6*top+3
    q0 = (k0 << b)+1
    stride = 6 << b
    size = top-low+1
    ok = bytearray(b"\1") * size
    for r in PRIMES[2:]:
        if r > max(size//4, 200):
            break
        inv = pow(stride, -1, r)
        s = q0 * inv % r
        t = (s - inv*((r+1)//2)) % r
        ok[s::r] = bytes((size+r-1-s)//r)
        ok[t::r] = bytes((size+r-1-t)//r)
    i = ok.find(1)
    while i >= 0:
        q = q0 - i*stride
        a = witness(q)
        if a is not None:
            c = witness(2*q-1)
            if c is not None:
                return b, k0-6*i, a, c
        i = ok.find(1, i+1)
    return None


def next_record(q):
    b = (q.bit_length()+1)//2
    while (3 << b) < 2*q:
        hi = min(2*q, (((1 << b)-1) << b)+1)
        while hi > q:
            lo = max(q, hi - (6*131072 << b))
            rec = find_in_range(lo, hi, b)
            if rec:
                return rec
            hi = lo
        b += 1
    raise ArithmeticError(f"no next pair after {q}")


def generate(path, digits):
    start = time.monotonic()
    rec = FIRST
    count = 0
    with path.open("w", newline="", encoding="ascii") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(HEADER)
        while True:
            writer.writerow(rec)
            count += 1
            q = (rec[1] << rec[0])+1
            if count % 50 == 0:
                print(f"{count} rows, {len(str(q))} digits, {time.monotonic()-start:.1f}s", flush=True)
                f.flush()
            if q >= 10**digits:
                return
            rec = next_record(q)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, default=DEFAULT_CSV)
    parser.add_argument("--digits", type=int, default=200, help="target q >= 10^digits")
    parser.add_argument("--generate", action="store_true", help="replace CSV by a freshly computed chain")
    args = parser.parse_args()
    if args.generate:
        generate(args.csv, args.digits)
    verify(args.csv, args.digits)
