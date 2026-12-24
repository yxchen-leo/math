"""Independent finite tests of the unbounded staircase theorem.
No external packages. The formal argument in independence.tex needs no finite bound.
Bits of series are indexed by the degree, with the constant at the low end.
"""
import json
from argparse import ArgumentParser
from pathlib import Path
from binary_faces import logrow, product


def order(x):
    assert x
    return (x & -x).bit_length()-1


def quotient(num, den, h):
    assert den & 1
    u = 0
    while num:
        k = order(num)
        if k >= h:
            break
        u ^= 1 << k
        num ^= den << k
    return u


def corner(m, h, transpose=False):
    """Normalized (m,0) entry, by direct expansion of the inverse of T."""
    mask = (2 << m)-1
    prev = [1]
    anchor, x = 1, 0
    for k in range(1, h):
        a = 1
        y = 0
        while a <= min(k, m+1):
            v = prev[k-a]
            if transpose:
                y ^= (v >> a) ^ (v << (a-1))
            else:
                y ^= (v << a) ^ (v >> (a-1))
            a *= 2
        y &= mask
        anchor |= (y & 1) << k
        x |= (y >> m) << k
        prev.append(y)
    return quotient(x, anchor, h)


def factor(h):
    """Construct B directly from B B* = F(t(z+1/z)), B(1)=1.
    The normalization follows from the identity at z=1, in characteristic 2.
    At each t-degree the strictly positive z-powers determine the new
    coefficients. The constant in z is set using B(1)=1.
    """
    rows = [1]
    for n in range(1, h):
        w = 1 << n if n & (n-1) == 0 else 0
        for i in range(1, n):
            y = rows[n-i]
            while y:
                w ^= rows[i] >> order(y)
                y &= y-1
        assert not w & 1
        rows.append(w ^ (w.bit_count() & 1))
    return [sum(((x >> i) & 1) << k for k, x in enumerate(rows)) for i in range(h)]


def rank(rows, h):
    piv = {}
    for x in rows:
        x &= (1 << h)-1
        while x:
            i = order(x)
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)


def tests(qmax):
    h = 8*qmax
    b = factor(h)
    # Independently construct the coefficients of J by reciprocal in z.
    inv = [quotient(1, b[0], h)]
    for j in range(1, qmax):
        z = 0
        for i in range(1, j+1):
            z ^= product(b[i], inv[j-i])
        inv.append(quotient(z, b[0], h))
    ht = [0] + [int(format(logrow(i, h), '0'+str(h)+'b')[::-1], 2) << 1
                for i in range(1, 2*qmax+1)]
    q = 1
    bands = []
    while q <= qmax:
        assert rank(b[:q+1], 2*q) == q+1
        assert rank(inv[:q], 2*q-1) == q
        assert rank(ht[1:2*q+1], 8*q-2) == 2*q
        pref = 0
        for m in range(2*q-1, q-1, -1):
            u = corner(m, h)
            v = corner(m, h, True)
            assert order(u) == 2*q-1 and not ((v ^ (u << 1)) % (1 << h))
            pref ^= b[2*q-1-m]
            assert not (u ^ (pref << (2*q-1))) % (1 << (4*q-1))
            # Include the tail of the infinite coefficient modulo t^h.
            d = 2*q
            r = 0
            while d <= h:
                for z in b[:d-m]:
                    r ^= z << (d-1)
                d *= 2
            assert not (r ^ u) % (1 << (4*q-1+m))
            w = product(u, u) << 1
            assert (ht[m+1] ^ ht[m-1] ^ quotient(w, 1 ^ w, h)) % (1 << h) == 0
        bands.append(dict(q=q, b_rank=q+1, j_rank=q, trace_rank=2*q, order=2*q-1))
        q *= 2
    return dict(precision=h, corners=2*qmax-1, bands=bands)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    parser = ArgumentParser()
    parser.add_argument('--qmax', type=int, default=64)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    if args.qmax < 1 or args.qmax & (args.qmax-1):
        raise ValueError('Expected a positive power of two.')
    answer = tests(args.qmax)
    print(answer)
    if args.save:
        Path(__file__).with_suffix('.json').write_text(json.dumps(answer, indent=2)+'\n',
                                                     encoding='utf-8')
