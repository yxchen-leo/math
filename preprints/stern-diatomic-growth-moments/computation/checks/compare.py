"""Independent integer/rational cross-check for the signed-moment obstruction.

No floating-point comparisons. This is a numerical illustration only.
For f(x,y)=sum_i v_i x^i y^(L-i), T f=f(x,x+y)+f(x+y,y).
If a v <= T v <= b v coefficientwise and v>0, the positive cone
gives a^N v <= T^N v <= b^N v. Evaluation at (1,1) gives the
same exponential growth rate as the Stern moments by comparison
with x^L+y^L. This bounds 2 mu_L between a and b.
"""
from math import comb, isqrt
from fractions import Fraction as F


def transfer(L):
    # Coefficient of x^j y^(L-j) from column i.
    return [[(comb(L-i, j-i) if i <= j else 0)
             + (comb(i, j) if j <= i else 0)
             for i in range(L+1)] for j in range(L+1)]


def bracket(L, steps=112, bits=464):
    mat = transfer(L)
    assert mat[0][0] == 2 and mat[L][L] == 2
    v = [comb(L, i) for i in range(L+1)]
    for _ in range(steps):
        z = [sum(a*b for a, b in zip(row, v)) for row in mat]
        assert z == z[::-1]
        # Scale and round. The final check uses the resulting integers exactly.
        shift = max(0, max(z).bit_length() - bits - L)
        v = [max(1, a >> shift) for a in z]
    ratios = [F(sum(a*b for a, b in zip(row, v)), t) for row, t in zip(mat, v)]
    return min(ratios), max(ratios)


def roots(bits):
    d = 1 << bits
    p = isqrt(5*d*d)
    assert p*p < 5*d*d < (p+1)**2
    return F(p, d), F(p+1, d)


def dyadic(z, bits, upper=False):
    d = 1 << bits
    return F(-((-z*d)//1) if upper else (z*d)//1, d)


def raised(lo, hi, n, bits):
    """Enclose a nonnegative integer power with outward dyadic rounding."""
    assert 0 <= lo <= hi and n >= 0
    x = y = F(1)
    for _ in range(n):
        x = dyadic(x*lo, bits)
        y = dyadic(y*hi, bits, True)
    return x, y


def sample(L, steps=112, bits=464):
    lo, hi = roots(bits)
    phi0, phi1 = (1+lo)/2, (1+hi)/2
    q0, q1 = 2-phi1, 2-phi0
    A, B = bracket(L, steps, bits)
    t, u = raised(phi0, phi1, L, bits)
    low = dyadic(A/u, bits)
    high = dyadic(B/t, bits, True)
    a0, a1 = raised(2/hi, 2/lo, L, bits)
    b0, b1 = raised((4 + q0**2)/5, (4 + q1**2)/5, L, bits)
    assert 0 < b0 <= b1
    s0, s1 = a0, a1
    for i in range(L):
        x, y = raised(q0, q1, i+1, bits)
        if i % 2 == 0:
            h, k = (4-y)/5, (4-x)/5
        else:
            h, k = (4+x)/5, (4+y)/5
        h, k = raised(h, k, L, bits)
        s0 += h
        s1 += k
    slack = 10*L**4*F(4, 5)**L
    assert low >= 1+s1-slack and high <= 1+s0+slack
    # Bound the relative contribution of the first odd gap.
    vals = [(z-1-b)/c for z in (low, high) for b in (a0, a1) for c in (b0, b1)]
    return low, high, min(vals), max(vals)


def decimal(z, digits, upper=False):
    d = 10**digits
    k = -((-z*d)//1) if upper else (z*d)//1
    return ('-' if k < 0 else '') + str(abs(k)//d) + '.' + str(abs(k) % d).zfill(digits)


if __name__ == '__main__':
    print('L,rho_lower,rho_upper,first_ratio_lower,first_ratio_upper')
    for L in (3, 4, 8, 16, 32, 64, 96, 128, 160, 192, 256):
        x, y, z, w = sample(L)
        print(L, decimal(x, 24), decimal(y, 24, True), decimal(z, 8),
              decimal(w, 8, True), sep=',', flush=True)
