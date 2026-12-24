"""Integer checks of the pointwise radius test and short-history obstruction."""
from verify_isolation import sigma, values
from random import Random


def signed(n, x, k):
    y = x
    for i in range(n+1, n+k):
        y = 2*y-i*(2*y > i)
    return n+k+1-2*y


def actual(n, x, k):
    assert 1 <= x <= n
    y = x
    for i in range(n+1, n+k):
        y = (2*y) % i
        assert y > 0
    return n+k+1-2*y, (2*y) % (n+k)


def check_radius():
    cases = exact = 0
    for n in range(1, 51):
        for k in range(1, 11):
            m, N = n+k, 1 << k
            tab = values(k, m)
            hits = set(tab[1::2])
            radii = {abs(signed(n, x, k)) for x in range(1, n+1)}
            for z in range(1-m, m):
                assert ((z-1) % N in hits) == (abs(z) in radii)
                cases += 1
            if m >= N:
                for A in range(1, N, 2):
                    for d in range(tab[A], m, N):
                        x = (m*A-sigma(A)-d)//N
                        assert actual(n, x, k) == (1+d, (m-d) % m)
                        exact += 1
    return cases, exact


def mesh_step(w, N, L):
    """Euclidean algorithm, checking the same bound as the pigeonhole lemma."""
    if L < 4096:
        rows = {}
        for i in range(L+1):
            p, y = divmod(w*i, N)
            t = y//(N//L)
            if t in rows:
                j, q = rows[t]
                return i-j, p-q
            rows[t] = i, p
        raise AssertionError('pigeonhole')
    p, r = divmod(w, N)
    a, b, c, d = 0, -1, 1, p
    z = N
    while r > N//L:
        Q, u = divmod(z, r)
        a, b, c, d, z, r = c, d, a-Q*c, b-Q*d, r, u
    return (c, d) if c > 0 else (-c, -d)


def construct(k, A, multiple=0):
    a = k//2-2
    h, L, H, N = a+5, 1 << a, 1 << (a+5), 1 << k
    u = sigma(A)*pow(A, -1, N) % N
    m = 256*L+1
    m += (u-m) % N + N*multiple
    n = m-k
    q, p = mesh_step(4*(m-h), N, L)
    assert 1 <= q <= L and abs(4*q*(m-h)-p*N) <= N//L
    g = 4*q
    if (g & -g).bit_length() % 2:
        g, p = 2*g, 2*p
    if A % H >= H//2:
        g, p = -g, -p
    B = [A+i*g for i in range(3)]
    assert all(t//H == A//H and t % 2 for t in B)
    x0 = (m*A-sigma(A))//N
    xs = [x0+i*p for i in range(3)]
    e = [m*t-sigma(t)-N*x for t, x in zip(B, xs)]
    assert e[0] == 0 and abs(e[1]) <= 128*L and abs(e[2]) <= 192*L
    assert all(1 <= x <= n+1 for x in xs)
    assert min(xs) < xs[1] < max(xs)
    assert e[1] and (e[1] & -e[1]) == (g & -g)
    for j in range(1, k+1):
        J = 1 << j
        y = []
        for t, f in zip(B, e):
            z, r = divmod(m*(t % J)-sigma(t % J)-f, J)
            assert r == 0 and 1 <= z <= m-j+1
            y.append(z)
        if j < k:
            assert 3 <= y[1] <= m-j-1
    x, d = (xs[1], e[1]) if e[1] > 0 else (n+2-xs[1], -2-e[1])
    assert 1 <= d and d*d <= 1024*N
    assert actual(n, x, k) == (1+d, m-d)
    return int(m < N), int(e[1] < 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    print('full-history radii, short-history lifts', check_radius())
    rng = Random(177356)
    tests = [construct(k, A) for k in range(6, 14) for A in range(1, 1 << k, 2)]
    for k in (14, 15, 16, 20, 24, 32, 48, 64, 100, 256, 512):
        for _ in range(150 if k <= 64 else 20):
            tests.append(construct(k, rng.randrange(1, 1 << k, 2), int(rng.randrange(8)==1)))
    print('all triples, M < 2^k, reflected', len(tests), *map(sum, zip(*tests)))
