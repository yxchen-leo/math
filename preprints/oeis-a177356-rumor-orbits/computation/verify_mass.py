"""Check the whole interval bijection and the classes of the four notes."""
from collections import Counter, defaultdict
from math import isqrt
from verify_isolation import sigma


def congruence_pairs(k):
    n = 1 << k
    out = defaultdict(set)
    grouped = defaultdict(set)
    for w in range(1, n, 2):
        a = sigma(w)
        inverse = pow(w, -1, n)
        m = n + (a*inverse) % n
        x = (m*w-a)//n
        assert 1 <= x <= m-k and x not in out[m]
        out[m].add(x)
        state = x
        for j in range(k-1, -1, -1):
            q, state = divmod(2*state, m-j)
            assert q == ((w >> j) & 1) and (state == 0) == (j == 0)
        for c in range(0, k+1):
            grouped[n+((a+c)*inverse) % n].add(c)
    assert sum(map(len, out.values())) == n//2
    return out, grouped


def brute(k):
    n = 1 << k
    out = defaultdict(set)
    window = defaultdict(set)
    for m in range(n, n*2):
        for x in range(1, m-k+1):
            y = x
            d = m-k+2-2*x
            for i in range(m-k+1, m):
                y = (2*y) % i
                d = 2*d + (i if d <= 0 else -i)
            if d == 1:
                assert 0 <= d-1 <= k
            if 1 <= d <= k+1:
                window[m].add(d-1)
            if 2*y == m:
                assert d == 1
                out[m].add(x)
    return out, window


def table(k):
    out, grouped = congruence_pairs(k)
    if k <= 10:
        exact, window = brute(k)
        assert exact == out
        assert all(window[m] <= grouped[m] for m in window)
    hist = Counter(map(len, out.values()))
    widths = (isqrt(k), isqrt(isqrt(k**3)), k)
    isolated = [(sum(all(t == 0 or t >= w for t in grouped[m]) for m in out),
                 sum(len(xs) for m, xs in out.items()
                     if all(t == 0 or t >= w for t in grouped[m])))
                for w in widths]
    return (k, len(out), sum(map(len, out.values())), max(hist), widths, isolated)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('length, distinct endpoints, pairs, maximum, widths, isolated endpoints and pairs')
    for k in list(range(1, 11)) + [12, 14, 16, 18]:
        print(table(k))
