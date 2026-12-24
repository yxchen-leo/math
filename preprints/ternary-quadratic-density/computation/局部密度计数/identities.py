"""Check the generating-function algebra in Z[t] by cross multiplication."""
import json
from pathlib import Path


def add(a, b, sign=1):
    c = [0] * max(len(a), len(b))
    for i, u in enumerate(a):
        c[i] += u
    for i, v in enumerate(b):
        c[i] += sign*v
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return tuple(c)


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return add(c, (0,))


class FractionFunction:
    def __init__(self, numerator, denominator=(1,)):
        self.n = (numerator,) if isinstance(numerator, int) else tuple(numerator)
        self.d = tuple(denominator)
        assert any(self.d)

    @classmethod
    def get(cls, x):
        return x if isinstance(x, cls) else cls(x)

    def __add__(self, other):
        u = self.get(other)
        return type(self)(add(mul(self.n, u.d), mul(u.n, self.d)), mul(self.d, u.d))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*self.get(other)

    def __rsub__(self, other):
        return other + (-1)*self

    def __mul__(self, other):
        u = self.get(other)
        return type(self)(mul(self.n, u.n), mul(self.d, u.d))

    __rmul__ = __mul__

    def __truediv__(self, other):
        u = self.get(other)
        return type(self)(mul(self.n, u.d), mul(self.d, u.n))

    def __pow__(self, n):
        ans = type(self)(1)
        for _ in range(n):
            ans *= self
        return ans

    def __eq__(self, other):
        u = self.get(other)
        return mul(self.n, u.d) == mul(self.d, u.n)


DATA = json.loads(Path(__file__).with_name('series.json').read_bytes())
t = FractionFunction([0, 1])
g = 1-t**2
e = 1-t


def recorded(k):
    item = DATA[k]
    return FractionFunction(item['numerator']) / g**item['power']


def check(n, initial, overlap, extra=0):
    assert initial == recorded(f'{n}/measure/all/primitive')
    assert (initial-overlap)/e+extra == recorded(f'{n}/measure/all/arbitrary')
    print('PASS exact rational functions, rank', n)


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O')
    check(1, t, 0)
    D2 = 2+t**2+t+(2*t**2+t**3+t**4)/g
    check(2, D2, sum(t**i for i in range(1, 6)), 1)

    p = 1+t+2*t**2/e+2*t**4/g
    b = 1+t+t**3+(t**2+t**4)/e
    q = (b+t+t**2*(p-1)+1-t**2)/g
    D3 = p+q-1-t-t**2/e
    O3 = (t+t**3+t**4 + t**3+t**5+(t**4+t**6)/e + t**2+t**5+t**6
          + t**5+t**3+t**7+t**6/e + t**7+t**5 + t**4/g)
    check(3, D3, O3)
    p0 = 1+t**2/e+t**4/g
    b0 = 1+t**3+t**4/e
    iso = p0-1+(b0+t+t**2*(p0-1))/g
    assert iso == recorded("3/measure/isotropic/primitive")
    assert D3-iso == recorded("3/measure/anisotropic/primitive")
    assert 2*iso-D3 == t**2/g
    print('PASS isotropic excess in rank three')

    a = 1+(t**2+2*t**3-t**5)/g**2
    p4 = a+t**4/g**2
    s = t+t**2*(p4-1)
    q4 = (a+s)/g
    D4 = p4+s+t**2*q4
    O4 = (t+t**4/e + t**3+t**2*(a-1) + t**2+t**6/e
          + t**5+t**4*(a-1) + t**7+t**9/g + t**4/g+t**8/g**2)
    check(4, D4, O4)
    for n in range(1, 5):
        a = recorded(f'{n}/image/all/primitive')
        assert a/e == recorded(f'{n}/image/all/arbitrary')
    print('PASS scaling identity for the four image series')


if __name__ == '__main__':
    main()
