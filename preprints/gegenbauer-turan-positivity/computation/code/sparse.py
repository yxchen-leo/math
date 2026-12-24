"""Exact sparse polynomials for the Gegenbauer coefficient checks.

Every coefficient is a Python integer. A key is a packed exponent tuple in
(X,Y,Z,T) order. We check an upper bound before every polynomial product,
so there is no carry between the four exponent slots.
"""
from __future__ import annotations


class Poly(dict):
    def __init__(self, arg=0):
        if isinstance(arg, dict):
            super().__init__(arg)
        elif type(arg) is int:
            super().__init__({0:arg} if arg else {})
        else:
            raise TypeError(arg)

    def __add__(self, other):
        r = Poly(self)
        for k, a in Poly(other).items():
            r[k] = r.get(k, 0) + a
            if not r[k]:
                del r[k]
        return r

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not self or not other:
            return Poly()
        if type(other) is int:
            return Poly({k:v*other for k, v in self.items()})
        if len(self) > len(other):
            return other*self
        # Each exponent fits into one byte. Require every input exponent < 128.
        for p in (self, other):
            if any(i >> 32 or (i & 0x80808080) for i in p):
                raise OverflowError('exponent needs wider slot')
        r = {}
        for i, a in self.items():
            for j, b in other.items():
                r[i+j] = r.get(i+j, 0) + a*b
        return Poly({i:v for i, v in r.items() if v})

    __rmul__ = __mul__

    def __pow__(self, k):
        if type(k) is not int or k < 0:
            raise ValueError(k)
        val = Poly(1)
        for _ in range(k):
            val *= self
        return val

    def exquo(self, divisor):
        """Divide exactly in T. Only divisors with a scalar leading term occur."""
        d = max(divisor) >> 24
        top = {i:a for i,a in divisor.items() if i >> 24 == d}
        if d <= 0 or set(top) != {d << 24}:
            raise ArithmeticError('leading coefficient')
        scale = top[d << 24]
        rem, quo = self, Poly()
        while rem:
            k = max(rem) >> 24
            if k < d:
                raise ArithmeticError('nonzero remainder')
            head = {i:a for i,a in rem.items() if i >> 24 == k}
            if any(a % scale for a in head.values()):
                raise ArithmeticError('not integral')
            part = Poly({i-(d << 24):a//scale for i,a in head.items()})
            rem -= part*divisor
            quo += part
        if quo*divisor != self:
            raise ArithmeticError('quotient verification')
        return quo

    def coeff(self, i):
        return Poly({k-(i << 24):a for k,a in self.items() if k >> 24 == i})

    def check(self, label):
        for k, a in self.items():
            if a <= 0:
                raise ArithmeticError((label, tuple(k.to_bytes(4,'little')), a))
        return len(self)


X,Y,Z,T = [Poly({256**i:1}) for i in range(4)]
