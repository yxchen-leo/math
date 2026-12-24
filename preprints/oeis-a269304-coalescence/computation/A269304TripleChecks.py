"""Check the rational inequalities used in A269304三个可变素因子.md.

Run with standard Python 3 and assertions enabled. This is arithmetic only.
"""
from fractions import Fraction as F
from itertools import permutations


def two_tangent():
    t = F(361, 1000)
    value = 1 / (1-t)**2 + 1/t
    derivative = 2 / (1-t)**3 - 1/t**2
    return min(value + (x-t)*derivative for x in (0, 1))


def three_tangent(light_index, numer_b, numer_c):
    weights = [F(1)]*3
    weights[light_index] = F(9, 16)
    b, c = F(numer_b, 1000), F(numer_c, 1000)
    x = weights[0] / ((1-b)*(1-b-c))
    y = weights[1] / (b*(1-c))
    z = weights[2] / c
    db = x/(1-b) + x/(1-b-c) - y/b
    dc = x/(1-b-c) + y/(1-c) - z/c
    return min(x+y+z+(u-b)*db+(v-c)*dc for u, v in ((0,0), (1,0), (0,1)))


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    bound2, bound3 = F(26,5), F(28,3)
    tangent = two_tangent()
    assert tangent > bound2
    print("pair", tangent)
    for i, (b, c, expected) in enumerate((
        (360, 284, F(4851047093875, 493413402624)),
        (266, 296, F(17862119482533625, 1890488308757664)),
        (326, 216, F(1142791035904625, 118152793397688)),
    )):
        actual = three_tangent(i, b, c)
        assert actual == expected and actual > bound3
        print("triple", i+1, actual)
    # For m=2 compare 2(w1+w2+w3)+4 sqrt(w1(w2+w3)) to 28/3.
    for x,y,z in set(permutations([F(1), F(1), F(9,16)])):
        assert bound3 > 2*(x+y+z)
        assert 16*x*(y+z) > (bound3-2*(x+y+z))**2
    # m >= 3.
    assert F(82,100)**3 < F(9,16)
    assert F(158,100)**3 < 4 and F(145,100)**3 < F(7,4)**2
    for u in (F(82+158,100), F(1)+F(145,100)):
        assert F(3,4)*u**3 > 10 > bound3
    assert bound2-1 == F(21,5) and bound3-bound2 == F(62,15)
    assert bound2-1 >= bound3-bound2
    coef = (bound3-1)/2
    assert coef == F(25,6)
    total = F(1,2) + (F(41,16)-F(1,2))/coef
    assert total == F(199,200) < 1
    print("sum of exponents <=", total)


if __name__ == "__main__":
    check()
