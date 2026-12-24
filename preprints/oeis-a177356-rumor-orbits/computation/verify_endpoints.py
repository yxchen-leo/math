"""Independent finite checks for the adjacent and longer endpoint arguments.

All word, residue, support and first-zero tests are exact. Numerical kernel
tests use the finite coefficient formulas and serve only as cross-checks.
"""

from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
from math import pi, sin, fsum


def step(m, d):
    return 2*d + (m if d <= 0 else -m)


def sigma(a):
    return sum(i << i for i in range(a.bit_length()) if (a >> i) & 1)


@lru_cache(32)
def unshifted(m, k):
    return Counter(m*a - sigma(a) for a in range(1, 1 << k, 2))


def coeff(s, x, m):
    base = (x << (m-s))-1
    return {w-base: count for w, count in unshifted(m, m-s).items()}


def check_transfer():
    cases = pairs = ties = first = 0
    for n in [*range(4, 25), 246, 247, 248, 255, 256, 502]:
        seeds = range(1, n+1) if n <= 24 else sorted({1, 2, 3, n//2, n//2+1, n})
        for x in seeds:
            d, actual, s, y = n+2-2*x, x, n, x
            prev = None
            seen = False
            count = 1
            for m in range(n+1, n+13):
                now = coeff(n, x, m)
                if prev is not None:
                    transferred = Counter()
                    for j, mult in prev.items():
                        for direction in (-1, 1):
                            transferred[2*j + direction*(m-1)] += mult
                    assert transferred == now
                prev = now
                if actual:
                    assert d == m+1 - 2*actual
                actual = 2*actual % m
                if not seen and d == 1:
                    first += 1
                    seen = True
                assert seen == (actual == 0)
                assert sum(c for j, c in now.items() if abs(j) < m) == count
                assert (now.get(0, 0) > 0) == (d == 0)
                active = coeff(s, y, m)
                assert {j:c for j, c in active.items() if abs(j)<m} == {d:1}
                assert (now.get(1, 0)-now.get(-1, 0) == 1) == (d == 1 and count == 1)
                if d == 0:
                    count *= 2
                    s, y = m, 1
                    ties += 1
                nxt = step(m, d)
                assert 2*abs(d)+abs(nxt) >= m
                d = nxt
                cases += 1
                pairs += int(count > 1)
    return cases, pairs, ties, first


def check_gaps():
    checked = 0
    for m in range(5, 128):
        for d in range(1-m, m, 2):
            a = abs(d)+1
            pos = d
            e, A = m-2*abs(d), 1
            for h in range(1, 16):
                pos = step(m+h-1, pos)
                assert (a << h)+abs(pos) >= m+h+1
                assert abs(pos) == abs(e)
                assert 0 < A < (1 << h) and A & 1
                assert a << h == (m+h)*A - sigma(A) + 1-e
                r = (h+1)//2
                q = 1 << r
                D = A % q
                assert m % q == ((sigma(D)+e-1)*pow(D, -1, q)-h) % q
                assert abs((a << h) - m*A) <= h*A + 1 + abs(e)
                A = 2*A + (1 if e <= 0 else -1)
                e = step(m+h, e)
                checked += 1
    return checked


def precise_weight(s, x, m, H, J, p):
    # For m close to 2^64, two terms of order m^2 cancel to leave order m.
    # Reduce by the period before evaluating any sine.
    with localcontext() as ctx:
        ctx.prec = 90
        half = Decimal('3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342')

        def sinpi(num):
            r = num % (2*H)
            if r > H:
                r -= 2*H
            z = half*r/H
            value = term = z
            for i in range(1, 128):
                term *= -z*z/((2*i)*(2*i+1))
                prev = value
                value += term
                if value == prev:
                    break
            return value

        scale = sinpi(2)
        u = V = A = wide = Decimal(0)
        for d, count in coeff(s, x, m).items():
            v = sinpi(2*d)/scale
            K = (sinpi((2*J+1)*d)/((2*J+1)*sinpi(d)))**(2*p) if d else Decimal(1)
            c = count*K
            u += c*(3*v-2*v*v)
            V += c*(1-v*v)
            A += c
            wide += c*((m+1)*v-2*v*v)
        assert abs(wide-u-(m-2)*(u-2*V+2*A)/3) < Decimal('1e-55')*max(1,abs(wide),abs(u))
        return tuple(map(float,(u,V,A,wide)))


def test_kernel(s, x, m):
    """Return u, V, A, W(M/2), all evaluated with the original H and J."""
    k = m-s
    H = 1 << (((4*(s+2)) << k)-1).bit_length()
    J, p = (H+m-1)//m, (m**3-1).bit_length()
    if m > (1 << 28):
        return precise_weight(s,x,m,H,J,p)
    w = pi/H
    terms = []
    for d, count in coeff(s, x, m).items():
        v = sin(2*w*d)/sin(2*w)
        kernel = (sin((2*J+1)*w*d)/((2*J+1)*sin(w*d)))**(2*p) if d else 1.
        terms.append((v, count*kernel))
    u = fsum(c*(3*v-2*v*v) for v,c in terms)
    V = fsum(c*(1-v*v) for v,c in terms)
    A = fsum(c for _,c in terms)
    wide = fsum(c*((m+1)*v-2*v*v) for v,c in terms)
    assert abs(wide-u-(m-2)*(u-2*V+2*A)/3) < 1e-7*max(1,abs(wide),abs(u))
    return u, V, A, wide


def check_kernel():
    checked = hits = ties = wide_hits = 0
    for n in [255, 256, 260, 301, 502, 503]:
        for x in sorted({1, 2, 3, n//4, n//3, n//2, n//2+1, n-1, n}):
            d, s, y = n+2-2*x, n, x
            prev = None
            for m in range(n+1, n+12):
                u, V, A, wide = test_kernel(s, y, m)
                assert (u > .5) == (d == 1)
                assert (V > .5) == (d == 0)
                assert u <= 0 or u > .75
                if prev is not None:
                    assert min(abs(prev),abs(u)) <= 6/(m-1)**4
                    assert abs(prev*u) <= 36/(m-1)**2
                hits += (d == 1)
                ties += (d == 0)
                if 1 <= d and 16*d <= 7*m+4:
                    assert A > 0 and wide > 0
                    wide_hits += 1
                if d == 0:
                    s, y = m, 1
                prev = u
                d = step(m, d)
                checked += 1
    return checked, hits, ties, wide_hits


def check_examples():
    products = []
    for a in [12, 14, 16, 18, 20, 22, 24, 26]:
        m, k = 1 << a, a//2
        n, x = m-k, 49 << (a-k-6)
        d = n+2-2*x
        for j in range(n+1, m):
            assert d > 1
            d = step(j, d)
        assert d == 15*m//64+1
        assert step(m,d) == -17*m//32+2
        assert step(m+1, step(m,d)) == -m//16+5
        u, v = [test_kernel(n,x,m+j)[0] for j in [0,2]]
        assert u < 0 and v < 0
        products.append((a, round(u*v, 5)))
    raw_sums = []
    for t in [6, 8]:
        a = 1 << (2*t-6)
        last = 1 << a
        m, b = last-t, last >> t
        n, x = m-1, (m+b)//2
        state = x
        values = []
        for j in range(m, last+1):
            assert 2*state != j+1
            state = 2*state % j
            assert (state == 0) == (j == last)
            if a < 512:
                values.append(test_kernel(n, x, j)[0])
        if values:
            assert values[-1] > .75 and sum(values) < 0
            raw_sums.append((t, sum(values)))
    return products, raw_sums


if __name__ == "__main__":
    print("Transfer cases, paired, ties, first zeros:", check_transfer())
    print("Odd-word gap and low-bit certificates:", check_gaps())
    print("Weighted cases, positives, ties, wider positives:", check_kernel())
    print("Lag-two products and signed sums:", check_examples())
