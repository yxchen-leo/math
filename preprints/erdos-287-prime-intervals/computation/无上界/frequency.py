"""Rational upper bounds for the contribution of composite partners.

Only integer and Fraction operations are used.  Each summand in the
midpoint-free upper sum is rounded towards +infinity.
"""
from fractions import Fraction as Q
from math import factorial

QUARTER = Q(1, 4)
GRID = 40000
SCALE = 10**20


def atan_bounds(q):
    # Consecutive partial sums for atan(1/q).
    lo = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(12))
    return lo, lo + Q(1, 25*q**25)


def pi_bounds():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    return 16*a - 4*d, 16*b - 4*c


def up(x, scale=SCALE):
    return -((-x.numerator * scale)//x.denominator)


def wplus(y):
    # 2 - 2 cos(y), Taylor terms up to degree 14, y in [0,5/2].
    v = y*y
    return 2*v*(Q(1, 2) + v*(Q(-1, 24) + v*(Q(1, 720) + v*(
        Q(-1, 40320) + v*(Q(1, 3628800) + v*(Q(-1, 479001600) +
        v*Q(1, 87178291200)))))))


def verify(label, low, high, A, D, coefficient, ceiling, grid=GRID):
    assert 0 < low <= high <= Q(5, 2)
    assert high**2 <= D and A >= D/4
    a = QUARTER

    def G(x):
        return A*x - D*(x*x/2-x**3/3)

    assert 4*G(a) >= D/4 and G(a) >= D/27
    assert grid % 4 == 0 and grid > 4
    norm = (A*A*a - 2*A*D*(a*a/2-a**3/3)
            + D**2*(a**3/3-a**4/2+a**5/5))

    # At x=0 integrate the upper bound high^2*x*(1-x).
    error = up(high**2/(2*grid**2))
    for j in range(1, grid//2):
        x = Q(j, grid)
        y = Q(j+1, grid)
        upper = wplus(high*y)*wplus(high*(1-x))/low**2
        gain = G(min(x, a))**2
        error += up(max(0, upper-gain)/(grid*x*(1-x)))
    semi = 4*Q(error, SCALE)
    tail = 4*high**6/(factorial(4)*factorial(7))/(1-high**2/360)
    total = norm + semi + tail
    prime = wplus(high)/low**2 - G(a)**2
    print(label, 'norm semi tail total prime, upper numerators / 10^9',
          *(up(y, 10**9) for y in (norm, semi, tail, total, prime)))
    assert prime < coefficient and total < ceiling


def main():
    alpha, beta = pi_bounds()
    assert Q('3.14159265') < alpha < beta < Q('3.14159266')
    verify('pi/2', Q('1.57079632'), Q('1.57079633'),
           Q('1.42'), Q('2.5'), Q('.727'), Q('.480'))
    verify('12/5', Q('2.4'), Q('2.4'),
           Q('2.23'), Q('5.76'), Q('.438'), Q('.985'))
    verify('121/50', Q('2.42'), Q('2.42'),
           Q('2.25'), Q('5.8564'), Q('.430'), Q('.998'))


if __name__ == '__main__':
    main()
