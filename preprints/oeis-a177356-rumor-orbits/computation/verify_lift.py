"""Exact integer checks of the two blocks on both sides of 2**(4*q).
The original input is fixed before its prefix word is read.
No floating point logarithms or moduli are used.
"""

def sig(a):
    total = 0
    while a:
        z = a & -a
        total += z * (z.bit_length() - 1)
        a -= z
    return total


def prefix(n, x, q):
    a = 0
    y = x
    for p in range(n+1, q):
        take = 2*y > p
        a = 2*a + (not take)
        y = 2*y - p*take
    return 2*a+1, q+1-2*y


def exponent(z):
    assert z > 0
    return (z & -z).bit_length()-1


def check(n, x, q, brute=True):
    k = q - n
    assert n >= 2 and q >= 4 and q%2 == 0 and k >= 1
    a = 4*q
    N = 1 << a
    m = N - 3*q + 2
    A, D = prefix(n, x, q)
    V = n+2-x
    s = q*A-sig(A)+2
    assert 1 <= A < (1 << k) and A%2 and s == (V << k) + 1-D
    assert 1 <= s < (1 << q)
    x0 = (m+2-4*A)//2
    assert 1 <= x0 <= m-1 and m+1-2*x0 == 4*A-1
    b = exponent(s)
    w = s >> b
    h = a-b
    p = N+q+h
    target = 1+(q+h)*w-sig(w)
    pred = [(N+q,1-s),(p,target)]
    assert 0 < target < (1 << (3*q-1))
    if brute:
        actual = []
        y = x0
        for t in range(m, N+5*q+1):
            d = t+1-2*y
            y = 2*y - t*(d <= 0)
            assert 1 <= y <= t
            if t > m and abs(d) <= (1 << (3*q-1)):
                actual.append((t, d))
        assert actual == pred, (n,x,q,actual,pred)
    if D == 1:
        assert w == (V >> exponent(V)) and target <= 1+5*q*V
    sufficient = (1 << k) > q and 1 + 5*q*V < 4*A-1
    if sufficient:
        assert (target < 4*A-1) == (D == 1)
        if D != 1:
            assert target >= 4*(1 << k) + 1
    return int(sufficient), int(sufficient and D == 1), b, target, (4*A-1).bit_length()


if __name__ == "__main__":
    count = ok = hits = 0
    for n in range(2,37):
        for x in range(1,n+1):
            for q in range(n+2-(n%2), n+50, 2):
                good, hit, *_ = check(n,x,q)
                count += 1
                ok += good
                hits += hit
    print("full pairs of blocks",count,"drop tests",ok,"true",hits)
    for triplet in [(2,1,32),(2,1,34),(3,1,32),(54,13,12230),(54,13,12232)]:
        good, hit, b, val, size = check(*triplet,brute=True)
        detail = val if val.bit_length() < 80 else f"integer with {val.bit_length()} bits"
        print(triplet, good, hit, b, detail, size)
