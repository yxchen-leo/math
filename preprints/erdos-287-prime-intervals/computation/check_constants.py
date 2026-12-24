"""Exact rational bounds for the switched sieve, without numerical quadrature errors."""
from fractions import Fraction as F
from math import factorial


def log_lower(y, terms):
    """Lower bound for log((1+y)/(1-y)) for 0 <= y < 1."""
    assert 0 <= y < 1
    return 2 * sum(y ** (2 * i + 1) / (2 * i + 1) for i in range(terms))


def integrand_upper(t):
    y = (1 - 3 * t) / (1 - t)
    upper = log_lower(y, 8) + 2 * y**17 / (17 * (1 - y * y))
    return upper / (t * (1 - t))


def main():
    a, b = F(9, 50), F(1, 3)
    n = 40
    h = (b - a) / n
    # The integrand is convex on [a,b], as proved in the accompanying note.
    trap = (integrand_upper(a) + integrand_upper(b)) / 2
    trap += sum(integrand_upper(a + i * h) for i in range(1, n))
    upper3 = h * trap
    upper5 = (1 - 5 * a)**4 / (factorial(5) * factorial(4) * a**5)
    lower = log_lower(F(7, 25), 5)
    assert upper3 < F(5602, 10000)
    assert upper5 < F(184, 10**6)
    assert lower > F(57536, 10**5)
    margin = 4 * (lower - upper3 - upper5)
    assert margin > F(59, 1000)
    for what, value in [('log(16/9) lower', lower), ('J3 upper', upper3),
                        ('J5 upper', upper5), ('difference lower', margin)]:
        print(f'{what:20} {float(value):.12f}')
    print('All rational inequalities passed.')


if __name__ == '__main__':
    main()
