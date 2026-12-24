"""Small dependency-free factorization helper for rare wide residuals.
Probable-prime tests can only reject. Positive primality conclusions
are proved by full n-1 order witnesses or trial division.
"""
from functools import lru_cache
from math import gcd, isqrt, prod

# Optional speedup for the larger period-14 products. A factor proposal
# is always checked for proper divisibility. Neither this library nor
# a probable-prime test is used as a primality certificate.
try:
    from flint import fmpz
except ImportError:
    fmpz = None

BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def basic(n):
    for p in BASES:
        if n % p == 0:
            return p
    return 1


@lru_cache(maxsize=100000)
def certified_prime(n):
    if n < 2:
        return False
    p = basic(n)
    if p != 1:
        return n == p
    if n < 1000000:
        return all(n % q for q in range(49, isqrt(n)+1, 2))
    s, h = 0, n-1
    while h % 2 == 0:
        s, h = s+1, h//2
    for a in BASES:
        v = pow(a, h, n)
        if v == 1:
            continue
        for j in range(s):
            if v == n-1:
                break
            v = v*v % n
        else:
            return False
    # For each q|n-1, prove ord_l(a) is divisible by the q-part
    # of n-1 for every prime l|n. Then n-1 divides l-1 and l=n.
    fs = factors(n-1)
    if prod(fs) != n-1:
        raise ArithmeticError('incomplete factorization')
    for q in set(fs):
        if not certified_prime(q):
            raise ArithmeticError('unproved factor')
        for a in range(2, min(n, 200)):
            if pow(a, n-1, n) != 1:
                return False
            if gcd(pow(a, (n-1)//q, n)-1, n) == 1:
                break
        else:
            return all(n % d for d in range(49, isqrt(n)+1, 2))
    return True


def divisor(n):
    p = basic(n)
    if p != 1:
        return p
    root = isqrt(n)
    if root*root == n:
        return root
    if fmpz is not None and n >= 100000000:
        for p, _ in fmpz(n).factor():
            d = int(p)
            if 1 < d < n and n % d == 0:
                return d
    # Pollard-Brent only proposes factors. Check each by division.
    for c in range(1, 25):
        y, span, g = 2, 1, 1
        while span <= 1 << 19 and g == 1:
            x = y
            for i in range(span):
                y = (y*y+c) % n
            for k in range(0, span, 64):
                save = y
                q = 1
                for i in range(min(64, span-k)):
                    y = (y*y+c) % n
                    q = q*(x-y) % n
                g = gcd(q, n)
                if g > 1:
                    break
            span *= 2
        if g == n:
            g = 1
            for i in range(64):
                save = (save*save+c) % n
                g = gcd(x-save, n)
                if g != 1:
                    break
        if 1 < g < n:
            return g
    for p in range(49, root+1, 2):
        if n % p == 0:
            return p
    raise ArithmeticError('no factor')


@lru_cache(maxsize=100000)
def factors(n):
    if n == 1:
        return ()
    if certified_prime(n):
        return (n,)
    d = divisor(n)
    if not (1 < d < n and n % d == 0):
        raise ArithmeticError('bad factor')
    return factors(d)+factors(n//d)


def divisors(n):
    ps = factors(n)
    if prod(ps) != n or not all(certified_prime(p) for p in ps):
        raise ArithmeticError('unproved factorization')
    out = [1]
    for p in sorted(set(ps)):
        out = [d*p**k for d in out for k in range(ps.count(p)+1)]
    return out
