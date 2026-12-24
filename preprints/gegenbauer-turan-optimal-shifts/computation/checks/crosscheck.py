"""Independent finite tests for the transformations of Proof.md.

The universal sign checks are in coefficients.py. These tests recompute
the original quotient using rational numbers and compare two completely
different forms of each coefficient. No symbolic checker is imported.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial as fact, prod


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def run(k, T):
    a = 3+T

    @lru_cache(None)
    def rise(s, n):
        return prod(a+r for r in range(s, s+n))

    @lru_cache(None)
    def odd(n):
        return prod(a+2*r+1 for r in range(n))

    @lru_cache(None)
    def even(n):
        return prod(a+2*r for r in range(n))

    @lru_cache(None)
    def m(K, i):
        if 2*i > K or i < 0:
            return 0
        den = fact(i)*fact(K-2*i)*odd(i)*odd(2*i)
        num = 2**i*fact(K)*rise(0, K)**2*rise(K, 2*i)
        return Q(num, den)

    def original(j):
        return sum((k+1)**2*m(k, i)*m(k, j-i)-k**2*m(k-1, i)*m(k+1, j-i)
                   for i in range(j+1))

    for delta in (-1, 0, 1):
        K = k+delta
        for i in range(K//2+1):
            r = K-2*i
            bare = even(i)*even(2*i)*rise(2*i, r)*rise(4*i, r)
            c = Q(2**i*fact(K), fact(i)*fact(r))
            need(m(K, i) == c*bare, ("factor", k, K, i))
            if i <= 2:
                w = (even(i)*even(2*i)*rise(2*i, 8-2*i)*rise(4*i, 8-4*i)
                     * rise(k-1, delta+1)*rise(k-1, delta+1+2*i))
                need(w*rise(8, k-9)**2 == bare, ("low", k, K, i))
            if r <= 10:
                q = (r+1)//2
                M, parity = divmod(k, 2)
                d = (delta+parity-r)//2
                C = (Q(2**(M-q-1)*fact(k-1), fact(M+1)*fact(2*q))
                     * even(M-q-1)*even(2*M-2*q-2))
                v = (2**(q+1+d)*(fact(2*q)//fact(r))*prod(k+u for u in range(delta+1))
                     * prod(M+u for u in range(d+1, 2))
                     * prod(a+2*(M+u) for u in range(-q-1, d))
                     * prod(a+2*(2*M+u) for u in range(-2*q-2, 2*d))
                     * rise(K-r, r)*rise(2*K-2*r, r))
                need(C*v == m(K, i), ("tail", k, K, i))

    @lru_cache(None)
    def R(i):
        return Q(2**i*rise(0, k+2*i-1), fact(i)*fact(k+1-2*i)*odd(i)*odd(2*i))

    count = 0
    for j in range(3, k-5):
        h = k-j
        b = h % 2
        p = a+k+j
        u = 3+k+j
        n = (u-b)*(2*k*k+6*h+4*j+2+(2*h+j+1)*T)
        d = u*h*j*(T+2*j)*(T+2*j+2)*(p-b)
        B = 2*(h-1)*j if h <= 2*j else 4*j*j

        def U(z):
            return B+3*z*(z+2)

        def f(z):
            return ((h+1-z)*(h-z)*(p-1+z)*(p+z)*(j-z)*(a+j-z-1)
                    * (a+2*j-2*z-1)*(a+2*j-2*z-3))

        def A(z):
            v = (k+1)*(a+k-1)*(h+1+z)*(h+1-z)*(p-1+z)*(p-1-z)
            for y in (z, -z):
                v -= Q(k, 2)*(a+k)*(h+1-y)*(h-y)*(p-1-y)*(p-y)
            return 2*v

        def adj(z):
            return A(z)-Q(B*n, d)*(Q((z+1)*f(z), U(z))+Q((1-z)*f(-z), U(-z)))

        def W(z):
            return rise(0, k-1)*rise(0, k)*R((j+z)//2)*R((j-z)//2)

        def removable(z, req):
            i, l = (j+z)//2, (j-z)//2
            available = Counter()
            for length in [k-1, k, k+2*i-1, k+2*l-1]:
                available.update(range(length))
            for r in [i, l, 2*i, 2*l]:
                available.subtract(range(1, 2*r, 2))
            available.subtract(req)
            need(min(available.values()) >= 0, ("divisor", k, j, z, req))

        pos = list(range(j % 2, min(j, h+1)+1, 2))
        last = pos[-1]
        for z in pos[:-1]:
            need(W(z)*f(z) == W(z+2)*f(-z-2), ("balance", k, j, z))
        need(f(last) == 0, ("boundary", k, j))
        s = sum(W(z)*A(z)*(2 if z else 1) for z in pos)
        need(2*original(j) == (k+1)*fact(k)**2*s, ("kernel", k, j))
        need(s == sum(W(z)*adj(z)*(2 if z else 1) for z in pos), ("sum", k, j))
        count += 1
        if j % 2:
            pos.remove(1)
            pos.remove(3)
            req = [j+2, h+2*j-4, h+2*j-3, 2*j-1, 2*j+3, 2*j+5]
            removable(1, req+([h+2*j-1] if b else []))
            total = W(1)*adj(1)+W(3)*adj(3)
            num = (A(1)*f(-3)+A(3)*f(1))*(B+45)*d-4*f(3)*f(1)*B*n
            need(total >= 0 and total*f(-3)*d*(B+45) == W(1)*num, ("first", k, j))
        if last >= h:
            r = last-2
            delta = last-h
            pos.remove(last)
            pos.remove(r)
            req = [2*j-3, 2*j-1, 2*j-2*delta, h+2*j-b]
            removable(r, req+([] if delta else [k-1]))
            total = W(last)*adj(last)+W(r)*adj(r)
            num = ((A(r)*f(-last)+A(last)*f(r))*U(-r)*d
                   + (r-1)*f(-r)*f(-last)*n*B)
            need(total >= 0 and total*f(-last)*d*U(-r) == W(r)*num, ("last", k, j))
        for z in pos:
            if z == 0:
                need(adj(0)*u*(p-b) == A(0)*b*T, ("centre", k, j))
            else:
                removable(z, [2*j-3, 2*j-1, h+2*j-b])
            need(adj(z) >= 0, ("interior", k, j, z))
    return count


if __name__ == "__main__":
    visits = sum(run(k, T) for T in (0, 1, Q(7, 3))
                 for k in [*range(14, 37), 47, 48, 61, 62])
    print("PASS", visits, "middle coefficients checked with exact rationals.")
