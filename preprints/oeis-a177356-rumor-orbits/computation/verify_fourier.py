"""Finite checks for the Fourier and central window arguments. Standard library only.

Complex arithmetic is a numerical cross-check. Coefficients, congruences,
collisions and the running residues are checked with exact integers.
"""

from cmath import exp, pi
from collections import Counter
from fractions import Fraction
from math import fsum, sin
from functools import lru_cache


def weight(a):
    return sum(i << i for i in range(a.bit_length()) if a >> i & 1)


def test_layers():
    largest_error = 0.0
    cases = vanished = 0
    for s in range(4, 18):
        bits = (s + 1).bit_length()
        for k in range(1, 10):
            m = s + k
            q = 1 << k
            H = q << bits
            roots = [exp(2j * pi * j / H) for j in range(H)]
            values = [0j] * H
            layers = [[] for _ in range(bits + 1)]
            for h in range(H):
                v = (1 - roots[2 * h % H]) * roots[m * h % H]
                for i in range(1, k):
                    v *= 1 + roots[(h * (s+i) << (k-i)) % H]
                values[h] = v
                order = H // (h & -h) if h else 1
                layers[max(0, order.bit_length() - 1 - k)].append(h)
            poly = Counter(m * a - weight(a) for a in range(1, q, 2))
            assert max(poly) + 2 < H
            delta = {x: poly[q*x] - poly[q*x - 2] for x in range(1, s+2)}
            assert sum(delta.values()) == 0
            assert set(delta.values()) <= {-1, 0, 1}
            for x, actual in delta.items():
                pieces = []
                for a, layer in enumerate(layers):
                    piece = sum(values[h] * roots[-h * q * x % H] for h in layer) / H
                    first = sum(d for y, d in delta.items() if (x-y) % (1 << a) == 0)
                    if a == 0:
                        expected = 0
                    else:
                        second = sum(d for y, d in delta.items() if (x-y) % (1 << (a-1)) == 0)
                        expected = (2 * first - second) / (1 << (bits-a+1))
                        if any(((s+i) & -(s+i)) == 1 << (i+a-1) for i in range(1, k)):
                            assert expected == 0
                            vanished += 1
                    largest_error = max(largest_error, abs(piece - expected))
                    pieces.append(piece)
                largest_error = max(largest_error, abs(sum(pieces) - actual))
                cases += 1
    assert largest_error < 1e-10
    return cases, vanished, largest_error


def test_energy():
    record = (Fraction(1), 0, 0)
    output = []
    for b in range(1, 11):
        q = 1 << b
        sig = list(map(weight, range(q)))
        total = 0
        for u in range(q):
            table = [0] * q
            for a in range(q):
                table[(u*a - sig[a]) % q] += 1
            score = sum(t*t for t in table)
            total += score
            record = max(record, (Fraction(score, q), b, u))
        assert 2*total == (b+2)*q*q
        if b < 3:
            continue
        V, h, u = record
        assert V >= Fraction(b+2, 2)
        crossed = set()
        for j in range(1, h+1):
            ys = Counter((u*a - sig[a]) % (1 << j) for a in range(1 << j))
            for y, count in ys.items():
                if 2*count >= b:
                    crossed.update(range(y, 1 << h, 1 << j))
        assert Fraction(len(crossed), 1 << h) >= Fraction(2, b*b*(b+2))
        output.append((b, Fraction(total, q*q), h, u, len(crossed)))
    return output


def fibers(k, c):
    modulus = 1 << k
    out = {}
    for a in range(1, modulus, 2):
        r = ((weight(a) - c) * pow(a, -1, modulus)) % modulus
        out.setdefault(r, []).append(a)
    return out


def test_constructions():
    direct = spliced = 0
    example = []
    for k in range(1, 15):
        # A first zero is tested at the direct endpoint for every word.
        for r, words in fibers(k, 0).items():
            m = (5 << k) + r
            n = m - k
            seeds = set()
            for a in words:
                x, rem = divmod(m*a - weight(a), 1 << k)
                assert not rem and 0 < x <= n and x not in seeds
                assert (x << k) // n == a
                seeds.add(x)
                state = x
                for j in range(k):
                    assert 2 < state < n + j
                    bit, state = divmod(2*state, n+j+1)
                    assert bit == (a >> (k-j-1)) & 1
                assert state == 0
                direct += 1
        # Test all conveniently small exponents for each length.
        groups = fibers(k, 1)
        for exponent in range(k+4, 140):
            m = (1 << exponent) - exponent
            n = m - k
            seen = set()
            for a in groups.get(m % (1 << k), []):
                x, rem = divmod(m*a - weight(a)+1, 1 << k)
                assert not rem and 0 < x <= n and x not in seen
                assert (x << k) // n == a
                seen.add(x)
                state = x
                ties = []
                for j in range(n+1, (1 << exponent)+1):
                    if 2*state == j+1:
                        ties.append(j)
                    state = 2*state % j
                    if j == m:
                        assert state == 1
                    assert (state == 0) == (j == 1 << exponent)
                assert ties == [m]
                if (k, exponent) == (8, 21):
                    example.append(x)
                spliced += 1
    assert len(example) == 12
    return direct, spliced, example


def test_window():
    cases = paired = overlapping = 0
    for s in list(range(4, 19)) + [246, 247, 248, 502]:
        for k in range(1, 13):
            m = s+k
            poly = Counter(m*a-weight(a) for a in range(1, 1 << k, 2))
            seeds = range(1, s+2) if s < 100 else {1, 2, (s+2)//2, s, s+1}
            for x in seeds:
                old = (x << k) - 1
                signed = {w-old: c for w, c in poly.items()}
                absolute = Counter()
                for d, c in signed.items():
                    absolute[abs(d)] += c
                core = [d for d in absolute if d < m]
                assert len(core) == 1
                d = core[0]
                mass = absolute[d]
                assert mass & (mass-1) == 0
                if mass > 1:
                    assert signed.get(d, 0) == signed.get(-d, 0)
                    paired += 1
                    overlapping += int(d == 0)
                assert all(v <= mass*m*(d+1) for d, v in absolute.items() if d >= m)
                cases += 1
    assert paired and overlapping
    return cases, paired, overlapping


@lru_cache(None)
def sum_probabilities(p, J):
    # Exact integer coefficients of (1+z+...+z^(2J))^(2p).
    a = [1]
    w = 2*J+1
    for _ in range(2*p):
        vals = []
        cur = 0
        for j in range(len(a)+w-1):
            if j < len(a):
                cur += a[j]
            if j >= w:
                cur -= a[j-w]
            vals.append(cur)
        a = vals
    n = w**(2*p)
    assert sum(a) == n and a == a[::-1]
    return [b/n for b in a]


def detector(m, k, x, root_check):
    s, q = m-k, 1 << k
    origin = q*x-1
    H = 1 << (4*(s+2)*q-1).bit_length()
    J, p = (H+m-1)//m, (m**3-1).bit_length()
    assert 2*p*J+2 < H//2
    w = 2*pi/H
    poly = Counter(m*a-weight(a)-origin for a in range(1, q, 2))
    yes, splice = poly[1]-poly[-1] == 1, poly[0] > 0
    u = v = 0.0
    for d, c in poly.items():
        assert 4*abs(d) < H
        r = sin(w*d)/sin(w)
        K = (sin((2*J+1)*w*d/2)/((2*J+1)*sin(w*d/2)))**(2*p) if d else 1
        u += c * (3*r-2*r*r)*K
        v += c * (1-r*r)*K
    assert (u > 0.75 if yes else u <= 0)
    assert (v > 0.75 if splice else v <= 0)
    if not root_check:
        return yes, splice, 0
    # Independent evaluation using only frequencies |h| <= 2pJ+2.
    vals = []
    for h in range(2*p*J+3):
        G = exp(1j*w*((h*(m-origin)) % H))
        for i in range(1, k):
            G *= 1 + exp(1j*w*((h*(s+i) << (k-i)) % H))
        vals.append(G)
    ext = [vals[2].conjugate(), vals[1].conjugate()] + vals
    P = sum_probabilities(p, J)
    terms_u, terms_v = [], []
    for h in range(2*p*J+1):
        j = h+2
        mult = (2 if h else 1)*P[h+2*p*J]
        first = (ext[j+1]-ext[j-1])/(2j*sin(w))
        second = (ext[j+2]-2*ext[j]+ext[j-2])/(-4*sin(w)**2)
        terms_u.append(mult*(3*first-2*second).real)
        terms_v.append(mult*(ext[j]-second).real)
    u1, v1 = fsum(terms_u), fsum(terms_v)
    assert (u1 > .5) == yes and (v1 > .5) == splice
    return yes, splice, max(abs(u-u1), abs(v-v1))


def test_detector():
    cases = direct = splice = transforms = 0
    worst = 0.
    for m in [256, 257, 260, 263, 512]:
        for k in range(1, 11):
            s = m-k
            seeds = {1, 2, (s+2)//2, s, s+1}
            for c in (0, 1):
                seeds.update((m*a-weight(a)+c) >> k for a in fibers(k, c).get(m % (1 << k), []))
            for x in sorted(seeds):
                if not 1 <= x <= s+1:
                    continue
                check = k <= 4 and m in (256, 257, 260)
                du, dv, err = detector(m, k, x, check)
                direct += du
                splice += dv
                cases += 1
                transforms += check
                worst = max(worst, err)
    assert direct and splice and worst < 1e-4
    return cases, direct, splice, transforms, worst


def test_prescribed_data():
    # Two families with (n,x) congruent to (8,1) modulo 6, first three bits 000.
    result = []
    for c, k, m, words in [(0, 14, 142126, [43, 1387]),
                            (1, 13, (1 << 101)-101, [77, 229])]:
        n = m-k
        assert n % 6 == 8 % 6 and m > (4 << k)
        last = (1 << 101) if c else m
        for a in words:
            x, err = divmod(m*a-weight(a)+c, 1 << k)
            assert not err and x % 6 == 1 and (x << k) // n == a
            state = x
            ties = []
            prefix = []
            for j in range(n+1, last+1):
                if 2*state == j+1:
                    ties.append(j)
                bit, state = divmod(2*state, j)
                if j <= m:
                    prefix.append(bit)
                assert (state == 0) == (j == last)
                if j == m:
                    assert state == c
            assert prefix[:3] == [0, 0, 0]
            assert prefix == [(a >> i) & 1 for i in reversed(range(k))]
            assert ties == ([m] if c else [])
            result.append((n, x, last-n))
    return result


if __name__ == "__main__":
    print("DFT cases, vanishing layer tests, max numerical error", test_layers())
    print("Exact moments and threshold counts", test_energy())
    print("Direct cases, spliced cases, twelve seeds", test_constructions())
    print("Window cases, paired, overlapping", test_window())
    print("Detector cases, direct, splice, independent transforms, max error", test_detector())
    print("Prescribed modulus and prefix (n, x, first zero step)", test_prescribed_data())
