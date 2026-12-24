"""Checks for the two-column interpolation and tower examples in §§47-48.

All tests are exact. The infinite claims are proved separately in the notes.
"""

from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import comb
from verify_pair import sigma, order, vp


def interpolate(j, p):
    """Recover the two columns, starting with the step of index -1."""
    assert j >= 0 and 1 <= p <= j + 2
    tail = []
    while j >= 0:
        b, c = (p & 1) * (j % 2), (p & 1) * (1 - j % 2)
        tail.append((b, c))
        p, j = (p + j * b + c) // 2, j - 1
    assert p == 1
    h, k = 1, 0
    for b, c in reversed(tail):
        h, k = 2*h+b, 2*k+c
    return h, k


def check_interpolation():
    checked = 0
    for j in range(82):
        for p in range(1, j+3):
            h, k = interpolate(j, p)
            assert not (h & (h >> 1)) and not (k & (k >> 1))
            assert sigma(h) - j * h - k == p
            checked += 1
    for j in range(3, 1024, 4):
        h, k = interpolate(j-1, (j+1)//2)
        h, k = h*2+1, k*2+1
        assert sigma(h) - j*h == k
        assert not (h & (h >> 1)) and not (k & (k >> 1))
    return checked


def breaks(n):
    """Sorted symbolic points k*a - sum k_i A_i for k=1,...,n."""
    result = [(0,)*n]
    def extend(prefix, rest, count):
        if not count:
            if len(prefix) == 1 or prefix[1] or not any(prefix[1:]):
                result.append(tuple(prefix + [0]*(n-len(prefix))))
        else:
            for u in range(rest, -1, -1):
                extend(prefix+[-u], rest-u, count-1)
    for k in range(1, n+1):
        extend([k], k-1, k-1)
    assert result == sorted(result) and len(result) == 2 + sum(
        1 + comb(2*j-1, j) for j in range(1, n))
    return result


def shifted(v, i, delta):
    return v[:i] + (v[i]+delta,) + v[i+1:]


def check_partition(n):
    end = breaks(n)
    # A pair is the relative denominator height and the coefficient of
    # the leading digit after removing the common factor kappa**j.
    states = [(0, 1)]
    for left, right in zip(end[1:], end[2:]):
        j = right[0]-1
        s = shifted(left, 0, -1)
        k = bisect_right(end, s)-1
        assert k < len(states)
        r = end[k+1]
        assert shifted(r, 0, 1) >= right
        d, c = states[k]
        terms = [(d+1, c)]
        for i, value in enumerate(r):
            if not value:
                continue
            child = shifted(s, i+1, 1)
            ci = bisect_right(end, child)-1
            assert ci < len(states)
            assert shifted(shifted(end[ci+1], 0, 1), i+1, -1) >= right
            v, z = states[ci]
            terms.extend([(d, value*c), (v, -value*z)])
        degree = max(x for x, _ in terms)
        leading = sum(y for x, y in terms if x == degree)
        last = right[1:] == (0,)*(n-1)
        if j == 1 and last:
            assert leading == 0
            states.append((0, 1))
        else:
            expect = 1 - (j*(j+1)//2 if last else 0)
            assert (degree, leading) == (j, expect) and leading != 0, (
                left, right, s, r, terms, (degree, leading), (j, expect))
            states.append((degree, leading))
    return len(states)


@lru_cache(None)
def stable_power(q):
    if q == 1:
        return 0
    odd = q >> vp(q, 2)
    if odd == 1:
        return 0
    d = order(odd)
    e = stable_power(d)
    if e < q.bit_length():
        e += q.bit_length()*d
    return pow(2, e, q)


def H(x):
    """Compute U^(-1)G(x) as a rational modulo one."""
    p, q = x.numerator, x.denominator
    d = order(q)
    s, t = 0, p
    for _ in range(d):
        s = 2*s+t
        t = 2*t % q
    z = -Fraction(2*s, q*((1 << d)-1)) % 1
    m = z.denominator
    return z * pow(stable_power(m), -1, m) % 1


def verify_rational_cells():
    # For j <= 3, p=3 also works. The only required nonzero factors are
    # 1, -2 and -5. This keeps the finite periods manageable.
    p = 3
    x = Fraction(1, p)
    end = breaks(4)
    vals = [x]
    kappa = -2 * pow(stable_power(p), -1, p) % p
    assert kappa == 1
    for left, right in zip(end[1:], end[2:]):
        j = right[0]-1
        s = shifted(left, 0, -1)
        k = bisect_right(end, s)-1
        r, w = end[k+1], vals[k]
        y = H(w)
        for i, v in enumerate(r):
            if v:
                y += v*(w-vals[bisect_right(end, shifted(s, i+1, 1))-1])
        y %= 1
        last = right[1:] == (0,)*3
        if j == 1 and last:
            assert y == x
        else:
            assert vp(y.denominator, p) == 1 + j
            scaled = y * p**(j+1)
            got = scaled.numerator * pow(scaled.denominator, -1, p) % p
            assert got == pow(kappa, j, p) * (1-(comb(j+1, 2) if last else 0)) % p
        vals.append(y)
    return len(vals), kappa


def finite_orbit(a=65536, p=3, rows=3):
    n = 1 << a
    d = n+2-2*(n//p)
    parts = []
    for j in range(rows):
        best, where = n*2, 0
        for t in range(j*a+1, (j+1)*a+1):
            if abs(d) < best:
                best, where = abs(d), t
            d = 2*d + (n+t if d <= 0 else -n-t)
        assert best > 1
        parts.append((where, (best << 25)//(n+where)))
    return parts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    print("two-column targets", check_interpolation())
    print("symbolic cells through row 9", check_partition(10))
    print("rational cells through row 3 and kappa mod 3", verify_rational_cells())
    print("orbit a=65536; minimizers of |D| and floor(2^25 |D|/M)", finite_orbit())
