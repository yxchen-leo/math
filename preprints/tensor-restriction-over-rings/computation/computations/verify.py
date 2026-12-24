"""Exact checks for Spectra and restriction of tensors over commutative rings.

Run with Python 3.10+ and no dependencies. Integer counts are exact. Decimals
in columns 4 and 5 illustrate the two lattice limits, without verifying them.
"""
from decimal import Decimal, localcontext
from itertools import combinations_with_replacement as multisets, product
from math import comb
from pathlib import Path
import argparse

DATA = Path(__file__).with_name("exact_counts.tsv")


def power(exps, n):
    # Exponents are given WITH multiplicities. Expand by ordinary convolution.
    p = [1]
    for _ in range(n):
        out = [0] * (len(p) + max(exps))
        for i, x in enumerate(p):
            for a in exps:
                out[i + a] += x
        p = out
    return p


def prefixes(p, q):
    a = b = best = 0
    for k in range(max(len(p), len(q))):
        a += p[k] if k < len(p) else 0
        b += q[k] if k < len(q) else 0
        if b and not a:
            return None  # impossible
        if a:
            best = max(best, (b + a - 1) // a)
    return best


def direct(a, b):
    # Sorted exponent lists for one source copy and the target.
    # Test a proposed number of copies by matching every individual slot.
    def feasible(r):
        if len(a) * r < len(b):
            return False
        return all(a[j // r] <= t for j, t in enumerate(b))

    lo, hi = 0, len(b)
    if not feasible(hi):
        return None
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if feasible(mid):
            hi = mid
        else:
            lo = mid
    return hi


def check_small():
    bank = [e for size in range(1, 4) for e in multisets(range(4), size)]
    total = impossible = 0
    for n in range(1, 5):
        p = {e: power(e, n) for e in bank}
        words = {e: sorted(map(sum, product(e, repeat=n))) for e in bank}
        for a, b in product(bank, repeat=2):
            r = prefixes(p[a], p[b])
            assert r == direct(words[a], words[b]), (a, b, n, r)
            assert (r is None) == (a[0] > b[0])
            impossible += (r is None)
            total += 1
    print(f"prefix counts vs expanded sorted words: {total} cases, {impossible} impossible")


def mass(n):
    term = z = 1
    for i in range(n // 2):
        term, rem = divmod(term * 4 * (n - i), i + 1)
        assert rem == 0
        z += term
    assert term == comb(n, n // 2) * 4 ** (n // 2)
    assert term <= z and 3 * z <= 4 * term
    return z


def critical_checks():
    # The two inequalities for r below correspond to the all-n bounds in CriticalCost.lean.
    indices = [*range(1, 101), 200, 201, 500, 501, 1000, 1001, 2000, 2001, 5000, 5001]
    rows = ["n\tZ_n\tcopies\tD_n_over_sqrt_n\tcopies_over_sqrt_n"]
    for n in indices:
        z = mass(n)
        m = 4 ** n
        r = (m + z - 1) // z
        assert (r - 1) * z < m <= r * z
        assert 9 * (n + 1) <= 16 * r * r
        assert (r - 1) ** 2 < 4 * (2 * n + 3)
        if n <= 100:
            p = power([0, 2, 2, 2, 2], n)
            assert sum(p[:n + 1]) == z
            assert prefixes(p, power([1] * 4, n)) == r
            assert prefixes(p, power([0, 2, 2, 2], n)) == 1
        if n <= 6:
            a = sorted(map(sum, product([0, 2, 2, 2, 2], repeat=n)))
            assert direct(a, [n] * m) == r
        with localcontext() as ctx:
            ctx.prec = 40
            t = Decimal(n).sqrt()
            u, v = Decimal(m) / z / t, Decimal(r) / t
            rows.append(f"{n}\t{z}\t{r}\t{u:.12f}\t{v:.12f}")
            if n in (100, 1000, 1001, 5000, 5001):
                print(f"n={n:4d}  copies={r:3d}  D_n/sqrt(n)={u:.10f}  copies/sqrt(n)={v:.10f}")
    return "\n".join(rows) + "\n"


def obstruction_checks():
    # In Q[x,y], x^(2n-1)y occurs in (x^2+xy)^n, but in no monomial
    # multiple of any degree-2n generator of (x^2,y^2)^n.
    for n in range(1, 101):
        assert comb(n, 1) == n > 0
        assert all(2*i > 2*n - 1 or 2*(n-i) > 1 for i in range(n+1))
    # In the rank-two example, after dividing by a^n and reducing
    # modulo the maximal ideal the source has rank 1 and the target 2^n.
    for n in range(1, 101):
        assert prefixes(power([0, 1], n), power([0, 0], n)) == 2**n
    print("both obstruction examples checked through n=100")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: the checks use assert.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate exact_counts.tsv")
    args = parser.parse_args()
    check_small()
    obstruction_checks()
    expected = critical_checks()
    if args.write:
        DATA.write_bytes(expected.encode("ascii"))
    assert DATA.read_text(encoding="ascii") == expected
    print(f"{DATA.name}: {len(expected.splitlines())-1} rows verified")
