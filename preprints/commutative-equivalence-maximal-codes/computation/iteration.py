"""Independent finite consistency checks on Section 5. See the proof for all n."""
from collections import Counter
from fractions import Fraction
from math import comb

from check import algebra
from subcodes import prefix_realization

if not __debug__:
    raise RuntimeError("Run Python without -O")


def counts(w):
    return w.count("a"), w.count("b")


def polynomial_times_one_minus_xy(poly):
    result = Counter()
    for (i, j), count in poly.items():
        result[i, j] += count
        result[i+1, j] -= count
        result[i, j+1] -= count
    return {ij: k for ij, k in result.items() if k}


def graft_realizations(C, w, stages):
    """Inductively map the whole iterated example except w^n into a prefix code."""
    base = C - {w}
    assert not ({w+"a", w+"b"} & C)
    perfect = prefix_realization(base | {w+"a", w+"b"})
    assert perfect is not None
    # A single finite tree supplies the two places for grafting any new stage.
    x, y = perfect[w+"a"], perfect[w+"b"]
    assert (x, y) == ("bababaaaaaaaaab", "bababbaaaabaaaa")
    depth = max(map(len, perfect.values()))
    assert depth == 28
    assert sum(1 << (depth-len(u)) for u in perfect.values()) == 1 << depth
    fixed = {v: perfect[v] for v in base}
    current = {}
    for n in range(1, max(stages)+1):
        extended = {w+v: (x if t[0] == "a" else y)+t[1:] for v, t in current.items()}
        current = fixed | extended
        assert len(current) == 323*n
        if n not in stages:
            continue
        assert set(current) == {w*k+v for k in range(n) for v in base}
        assert all(counts(v) == counts(t) for v, t in current.items())
        targets = sorted(current.values())
        assert all(not right.startswith(left) for left, right in zip(targets, targets[1:]))
    print("PASS. Explicit prefix realizations by grafting, with one occurrence deleted.")


def test():
    P, Q, C = algebra()
    w = "a"*9 + "bbabb"
    assert w in C and counts(w) == (10, 4)
    assert sum(counts(x) == (10, 4) for x in C) == 4
    assert sum(x.count("a") == 21 for x in C) == 2
    assert sum(x.count("b") == 9 for x in C) == 16
    assert all(x.count("a") <= 21 and x.count("b") <= 9 for x in C)
    assert max(map(len, C)) == 28
    # A finite polynomial H = T_C - 1 + Z, with no monomial Z^k.
    H = Counter()
    for u, a in P.items():
        for v, b in Q.items():
            H[counts(u+v)] += a*b
    assert H[0, 0] == 1 and H[10, 4] == -1
    H[0, 0] -= 1
    H[10, 4] += 1
    assert all(value >= 0 for value in H.values())
    assert all(i+j <= 27 and (i, j) not in {(0, 0), (10, 4)}
               for (i, j), value in H.items() if value)
    assert sum(H.values()) == 323
    samples = (1, 2, 3, 4, 5, 8, 15, 25)
    graft_realizations(C, w, samples)
    for n in samples:
        # Enumerate the actual words. Independently compare with the polynomial.
        D = {w*n} | {w*k + v for k in range(n) for v in C if v != w}
        assert len(D) == 323*n+1
        assert max(map(len, D)) == 14*n+14
        Z = 10*n, 4*n
        U = {x for x in D if x.count("a") <= Z[0] and x.count("b") <= Z[1]}
        assert len(U) == (88 if n == 1 else 323*n-253)
        score = sum(comb(14*n-len(u), 10*n-u.count("a")) for u in U)
        assert score == comb(14*n, 10*n)+1
        K = Counter({(0, 0): 1, Z: -1})
        for k in range(n):
            for (i, j), value in H.items():
                K[i+10*k, j+4*k] += value
        assert {ij: c for ij, c in K.items() if c < 0} == {Z: -1}
        neg = Counter({(0, 0): 1})
        freq = Counter(map(counts, D))
        neg.subtract(freq)
        assert polynomial_times_one_minus_xy(K) == dict(neg)
        # Rational evaluations check the Kraft sums of several letter lifts.
        for p in (Fraction(1, 2), Fraction(2, 3), Fraction(1, 4), Fraction(4, 7)):
            assert sum(k*p**i*(1-p)**j for (i, j), k in freq.items()) == 1
        print(f"n={n:2d}  size={len(D):4d}  obstruction={len(U):4d}  excess=1")
    print("PASS. Finite checks on the iteration. The all-n argument is in Section 5.")


if __name__ == "__main__":
    test()
