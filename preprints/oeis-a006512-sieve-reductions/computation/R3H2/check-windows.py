from math import isqrt
from collections import Counter


def number_of_factors(n, ps):
    total = 0
    for p in ps:
        if p*p > n:
            break
        while n % p == 0:
            total += 1
            n //= p
    return total + (n > 1)


def count(z):
    x = z**5
    first = x//2 + 1
    limit = isqrt(x)
    primes = bytearray([1]) * (limit+1)
    primes[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if primes[p]:
            primes[p*p::p] = bytes((limit-p*p)//p + 1)
    ps = [p for p, prime in enumerate(primes) if prime]
    increment = bytes(range(1, 256)) + bytes(1)
    classes = Counter()
    verified_twins = 0
    u = v = 0
    for a in range(first, x+1, 2**21):
        size = min(x+1-a, 2**21)
        prime = bytearray([1]) * (size+2)
        valid = bytearray([1]) * size
        m = bytearray(size)
        for q in ps:
            off = max(q*q - (a-2), (2-a) % q)
            if off < size+2:
                prime[off::q] = bytes((size+1-off)//q+1)
            start = (-a) % q
            if q <= z:
                valid[start::q] = bytes((size-1-start)//q+1)
            else:
                m[start::q] = m[start::q].translate(increment)
        i = prime.find(1)
        while 0 <= i < size:
            if valid[i]:
                classes[m[i]] += 1
                if z <= 24:
                    k = number_of_factors(a+i, ps)
                    assert 1 <= k <= 4
                    u += (k == 3)
                    v += (-1)**k
            verified_twins += prime[i+2]
            i = prime.find(1, i+1)
    assert classes[0] == verified_twins
    s = sum(classes.values())
    i = sum(k*v for k, v in classes.items())
    j = sum(k*(k-1)//2*v for k, v in classes.items())
    b = classes[2] + classes[3]
    assert 20*i - 19*s - 10*j == s + 10*b - 20*classes[0]
    if z <= 24:
        assert v + 2*classes[0] + 2*u == s
        assert 10*v + 20*u + 10*b - 9*s == s + 10*b - 20*classes[0]
    return z, [classes[k] for k in range(5)], s, i, j, 20*classes[0] - s - 10*b, ((u, v) if z <= 24 else '-')


if __name__ == '__main__':
    print('z [m=0..4] S I J 20T-S-10B (U,V)')
    for z in (2, 3, 5, 8, 10, 12, 16, 20, 24, 32, 40, 48):
        print(*count(z), flush=True)
