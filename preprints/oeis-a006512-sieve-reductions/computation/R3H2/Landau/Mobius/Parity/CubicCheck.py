"""Exact finite tests. No estimates about unbounded z are assumed or inferred.

Each log is a vector of prime valuations. For the identity with two logs
we check a bilinear coefficient for every ordered prime pair separately.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from math import isqrt, prod
from sys import argv


def root_power(x, a, b):
    """Exact floor x^(a/b), 0 < a < b."""
    v = x**a
    l, r = 1, x+1
    while l+1 < r:
        t = (l+r)//2
        if t**b <= v:
            l = t
        else:
            r = t
    return l


def tables(n):
    div = [[] for _ in range(n+1)]
    mu = [1]*(n+1)
    ell = [1]*(n+1)
    sp = [0]*(n+1)
    for i in range(1, n+1):
        for m in range(i, n+1, i):
            div[m].append(i)
        if i > 1:
            if not sp[i]:
                for m in range(i, n+1, i):
                    if not sp[m]:
                        sp[m] = i
            m = i//sp[i]
            ell[i] = -ell[m]
            mu[i] = -mu[m] if m % sp[i] else 0
    return div, mu, ell, sp


def factors(n):
    a = []
    while n > 1:
        a.append(sp[n])
        n //= sp[n]
    return a


def valuation(n, p):
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def pair_count(h, high):
    # ordered pairs, both <= high
    return max(0, bisect_right(div[h], high)-bisect_left(div[h], (h+high-1)//high))


def triple_count(h, low, high):
    # all three factors are > low and <= high. Sort only for speed.
    ans = 0
    for a in div[h]:
        if a**3 > h or a > high:
            break
        if a <= low:
            continue
        m = h//a
        for b in div[m]:
            if b*b > m or b > high:
                break
            if b < a or b*high < m:
                continue
            c = m//b
            ans += 1 if a == c else 3 if a == b or b == c else 6
    return ans


def check_cubic(j, q, f, m2, m3):
    s = isqrt(j)
    assert j < (q+1)**3 and f <= q <= s and s*q*f < j
    assert (s*f)**3 < j*j
    k = sum(mu[d] for d in div[j] if d*d < j)
    c = sum(nu[d]*pair_count(j//d, s) for d in div[j] if d <= f)
    # right side multiplied by 6. Combine the short d_i with product d.
    a = {}
    for d in div[j]:
        h = j//d
        v2 = m2[d]*pair_count(h, s) if d > f else 0
        v3 = m3[d]*triple_count(h, f//d, s) if m3[d] else 0
        if v2 or v3:
            a[h] = -9*v2 + 2*v3
    pf = factors(j)
    vp = Counter(pf)
    la = 1 if len(vp) == 1 else 0
    sign = 0
    for p, v in vp.items():
        lhs = 6*la + (3*c-6*k)*v
        rhs = sum(y*valuation(h,p) for h,y in a.items())
        assert lhs == rhs, (j,p,q,f,k,c,lhs,rhs)
        sign = (lhs > 0) - (lhs < 0)
    if sign:
        while len(pf) > 3:
            pf = sorted([pf[0]*pf[1]]+pf[2:])
        assert len(pf) == 3 and prod(pf) == j and f < pf[0] and pf[-1] <= s, (j,pf)
    return sign, c


def check_long_moment(q, threshold):
    # Cross coefficient of log p * log l, with p|q and l|(q-2).
    # Compute the complementary side independently using Liouville.
    w = q-2
    ep = ell[q]*ell[w]
    for p in set(factors(q)):
        for l in set(factors(w)):
            left = right = 0
            for d in div[q]:
                for e in div[w]:
                    if d*e <= threshold:
                        left += mu[d]*mu[e]*valuation(d,p)*valuation(e,l)
                    if threshold*d*e < q*w:
                        r, t = q//d, w//e
                        right += ep*ell[d]*ell[e]*(mu[r]*mu[t])**2 * valuation(r,p)*valuation(t,l)
            assert left+right == (len(set(factors(q))) == len(set(factors(w))) == 1), (q,p,l)


def check_moving(j, cuts):
    for p in set(factors(j)):
        for a,b in cuts:
            assert j > b
            u = v = high = 0
            for d in div[j]:
                e = j//d
                v1 = sum(1 for h in div[e] if h>b and h>1 and set(factors(h)) == {p})
                if d <= a:
                    u += mu[d]*v1
                    v += mu[d]*(valuation(e,p)-sum(1 for t in div[e] if 1<t<=b and
                                                    set(factors(t)) == {p}))
                else:
                    high += mu[d]*v1
            assert u == v and u+high == (len(set(factors(j)))==1), (j,p,a,b)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    zvals = [int(x) for x in argv[1:]] or [5,7,9,10,12]
    N = max(zvals)**5
    div,mu,ell,sp = tables(N)
    nu = [sum(mu[d]*mu[j//d] for d in div[j]) for j in range(N+1)]
    total = checked = 0
    print('z X Q F entries positive negative zero nonzero_C')
    for z in zvals:
        x = z**5
        Q, F = root_power(x,1,3),root_power(x,999,10000)
        m2,m3 = [0]*(x+1),[0]*(x+1)
        for a in range(1,Q+1):
            for b in range(1,Q+1):
                m2[a*b] += mu[a]*mu[b]
                for c in range(1,Q+1):
                    m3[a*b*c] += mu[a]*mu[b]*mu[c]
        cc = Counter()
        b0 = x//2-1
        for j in range(b0,x+1):
            s,t = check_cubic(j,Q,F,m2,m3)
            cc[s] += 1
            if t:
                cc['C'] += 1
        print(z,x,Q,F,x-b0+1,cc[1],cc[-1],cc[0],cc['C'],flush=True)
        total += x-b0+1
        if z <= 7:
            # X^1.1428 = z^5.714 = z^(2857/500)
            thr = root_power(z**10,2857,5000)
            cuts=[(root_power(x,a,10000),root_power(x,b,10000)) for a,b in
                  [(2490,2490),(2500,2490),(4790,200),(4514,476)]]
            for r in range(x//2+1,x+1):
                if r % 2:
                    check_long_moment(r,thr)
                    check_moving(r,cuts)
                    check_moving(r-2,cuts)
                    checked += 1
    print('Cubic and support identities verified at',total,'window entries (including repeats).')
    print('Complementary crossing and four moving cutoffs verified at',checked,'odd shifts.')
