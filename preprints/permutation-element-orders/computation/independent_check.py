"""Second, standalone exact check. Only the Python standard library is used.

Prime detection by trial division. Count cumulative coefficients in one
large integer with unused high bits in every digit. For the comparison
use bounds for exp of dyadic square roots, without evaluating a log.
"""
import json
from hashlib import sha256
from math import isqrt, factorial
from pathlib import Path

TOP = 25_000
WIDTH = 208
GUARD = 4
ONE = 1 << 72
K = 19


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def cumulative_counts(N=TOP):
    stop = (1 << (WIDTH * (N+1))) - 1
    base = 1 << WIDTH
    # The initial polynomial is 1 + X + ... + X^N, so no final prefix sum.
    v = stop // (base-1)
    top_mask = v * (base - (base >> GUARD))
    for p in range(N, 1, -1):
        if not prime(p):
            continue
        assert v & top_mask == 0
        # Multiplication by the p-factor in descending prime order.
        prev = v
        cnt, j = 1, p
        while j <= N:
            v += (prev << (WIDTH*j)) & stop
            cnt += 1
            j *= p
        assert cnt <= 1 << GUARD and v <= stop
    buf = v.to_bytes(WIDTH//8*(N+1), 'little')
    step = WIDTH//8
    return [int.from_bytes(buf[i:i+step], 'little') for i in range(0,len(buf),step)]


def exp_range(c, n):
    """Return enclosing integers for ONE * exp((c / 100000) sqrt(n))."""
    def up(a, b):
        return (a+b-1)//b
    m = isqrt(n*ONE**2)
    r, s = c*m, c*(m+1)
    den = 100_000 * ONE * 256
    assert 0 < r < s < den
    a = b = x = y = ONE
    for j in range(1, K+1):
        a = a*r//(j*den)
        b = up(b*s, j*den)
        x += a
        y += b
    y += up(2*ONE, factorial(K+1))
    for _ in range(8):
        x = x*x//ONE
        y = up(y*y, ONE)
    return x, y


def verify():
    if not __debug__:
        raise SystemExit('Use Python without -O or -OO')
    a = cumulative_counts()
    assert a[60] == 2083 and a[66] == 3025
    for n in range(1, TOP+1):
        z = a[n]*ONE
        if n == 66:
            assert exp_range(98653, n)[1] < z < exp_range(98654, n)[0]
        elif n == 60:
            assert exp_range(98648, n)[1] < z < exp_range(98653, n)[0]
        else:
            assert z < exp_range(98648, n)[0], n
    h = sha256()
    for i, v in enumerate(a):
        h.update(('%d %d\n' % (i,v)).encode('ascii'))
    results = json.loads(Path(__file__).with_name('orders.json').read_bytes())
    assert results['coeff_sha256'] == h.hexdigest()
    print('Checked', TOP, 'positive degrees by integer packing and exponential bounds')
    print('Cumulative coefficient SHA-256', h.hexdigest())
    return a


if __name__ == '__main__':
    verify()
