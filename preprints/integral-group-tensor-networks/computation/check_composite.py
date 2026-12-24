"""Exact finite examples for the composite-modulus and slice bounds. Python >= 3.10."""
from collections import Counter
from itertools import product
from math import comb
import json


def digit_family(k, q):
    # In k-1 positions use 0 for common label 0. For label 1 use e_i
    # at the first k-1 sites and minus the all-ones vector at the last.
    z = (0,) * (k - 1)
    one = [tuple(int(j == i) for j in range(k - 1)) for i in range(k - 1)]
    one.append((q - 1,) * (k - 1))
    assign = [[z, item] for item in one]
    checked = {}
    for bits in product((0, 1), repeat=k):
        ok = all(sum(assign[i][bits[i]][j] for i in range(k)) % q == 0
                 for j in range(k - 1))
        assert ok == (len(set(bits)) == 1)
        checked[bits] = int(ok)
    return checked


def weight(q, j):
    # q=2,3 are prime, so this is the single prime shift.
    return int(j % q == 0) - int((j + 1) % q == 0)


def local_expansion(k, q):
    alphabet = range(q)
    for phases in product(alphabet, repeat=k):
        value = sum(weight(q, phases[-1] + sum(s)) *
                    int(all(x == a for x, a in zip(phases, s)))
                    for s in product(alphabet, repeat=k-1))
        assert value == weight(q, sum(phases))


def phase_table(k, q, n, size):
    # For a given character tuple use independence of the n(k-1) free digits.
    # Compute the full distribution of the sum of all its phases in Z/q.
    words = list(product(range(q), repeat=n))[:size]
    assert len(words) == size
    table = {}
    for labels in product(range(size), repeat=k):
        counts = Counter({0: 1})
        for j in range(n):
            for i in range(k - 1):
                delta = words[labels[i]][j] - words[labels[-1]][j]
                nxt = Counter()
                for s, count in counts.items():
                    for v in range(q):
                        nxt[(s + delta * v) % q] += count
                counts = nxt
        tot = sum(counts.values())
        assert tot == q ** (n*(k - 1))
        ans = sum(weight(q, t)*c for t,c in counts.items())
        assert ans == tot * int(len(set(labels)) == 1)
        table[labels] = ans
    return table


def mixed():
    # A = Z/2 x Z/3, k=4, N=3. For modulus 4 the prime-power component is
    # Z/2 and the invertible one is Z/3. For modulus 3 the roles reverse.
    k, n = 4, 3
    size = 2 * min(2**n, 3**n)
    diag, phase = {}, {}
    for q in (2, 3):
        local_expansion(k, q)
        diag[q] = digit_family(k, q)
        phase[q] = phase_table(k, q, n, size//2)
    tests = [(4,3), (2,3), (2,9), (4,9), (8,27)]
    coeff = {}
    for a,b in tests:
        # b*inv(b mod a) is a CRT idempotent modulo ab.
        e2 = b*pow(b,-1,a)*pow(3**(n*(k-1)), -1, a)
        e3 = a*pow(a,-1,b)*pow(2**(n*(k-1)), -1, b)
        coeff[a*b] = e2,e3
    nonzero = count = 0
    for labels in product(range(size), repeat=k):
        bits = tuple(x % 2 for x in labels)
        chars = tuple(x//2 for x in labels)
        u = phase[3][chars]*diag[2][bits]
        v = phase[2][chars]*diag[3][bits]
        expected = int(len(set(labels)) == 1)
        for D,(c2,c3) in coeff.items():
            assert (c2*u + c3*v) % D == expected
            count += 1
        nonzero += expected
    assert nonzero == size
    return dict(group="C2 x C3", k=k, N=n, moduli=sorted(coeff), output_labels=size,
                local_terms=2**(k-1)+3**(k-1), comparisons=count, diagonal=nonzero)


def parity():
    results=[]
    for k,n in [(3,3),(4,3),(5,2)]:
        rows = list(product(range(2), repeat=n))
        patterns = list(product(range(k+1),repeat=n))
        for inputs in product(rows,repeat=k):
            val = all(sum(x[r] for x in inputs)%2 == 0 for r in range(n))
            terms = sum(all(p == k or inputs[p][r] == 1 for r,p in enumerate(e))
                        for e in patterns)
            assert terms%2 == int(val)
        for e in patterns:
            w = 1
            for p in range(k):
                w *= (k-1)**(n-e.count(p))
            assert w >= (k-1)**((k-1)*n)
        results.append(dict(k=k,n=n,inputs=2**(k*n),monomials=len(patterns)))
    for k in range(3,11):
        for n in range(201):
            s = sum(comb(n,i) for i in range(n//k+1))
            assert s**k * (k-1)**((k-1)*n) <= k**(n*k)
    return dict(parity_expansions=results, binomial_bounds=8*201)


def test_four():
    # H=F_2^2 inside UT_3(F_2)^2. Reject J=2 at the stated edge cost.
    # sqrt(2)>7/5, so (C * 4^sqrt(2) / 8)^2 > 2 follows from
    # raising (4 * 4^(7/5) / (8 * 3^(3/4)))^2 > 2 to the 10th power.
    assert 2*25 > 49
    assert 4**20 * 4**28 > 2**10 * 8**20 * 3**15
    return dict(group="UT_3(F_2)^2",g=64,h=4,d=16,minimum_number_proved=3)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print(json.dumps(dict(mixed=mixed(),weighted=parity(),four=test_four()),indent=2))
