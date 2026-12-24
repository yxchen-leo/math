"""Small exact inequalities for centering the W vertices on a path.

All bounds used in the proof are fractions.  This does not call the
shooting method or estimate the minimum by sample values.
"""
from fractions import Fraction as Q
from math import ceil

if not __debug__:
    raise RuntimeError("Run without -O")


def U(x, m=8):
    # atanh(x)/x, with the tail bounded above by a geometric series
    assert 0 <= x < 1
    return (sum(x**(2*j)/(2*j+1) for j in range(m))
            + x**(2*m)/((2*m+1)*(1-x*x)))


def p_first(w, y):
    return 1/(1+((1+2*y)/(1-2*y))**w)


def L(w, y):
    t = p_first(w, y)/y
    assert 0 < t <= 1
    return t*(2-t)


def B(y):
    return Q(2,3)*U(2*y)**2-4*y*y


def short_tail():
    # Bound the first ten steps from above, rounding upwards after each
    # operation assigning a new probability or odds.  If the midpoint was
    # already reached, q >= 1/2 would contradict the same upper bounds.
    m = 10**6
    def up(z):
        return Q(ceil(m*z), m)
    q = Q(236,1000)
    odds = up((q/(1-q))**2)
    for j in range(10):
        q = up(q+up(odds/(1+odds)))
        assert q < Q(1,2)
        odds = up(odds*q/(1-q))
    p = up(odds/(1+odds))
    x = Q(1,2)-q
    assert q == Q(44765,100000) and p == Q(2537,m)
    assert p < Q(26,10000) < x*x/(1+x)
    print("PASS w=2 ten outward-rounded steps: q10 <=", q, "p11 <=", p, "< 13/5000 < residual bound")


def test_small():
    # The right side is convex as a function of y^2, so the endpoints
    # give upper bounds over each interval. The left side is decreasing.
    for a,b,l,u in [(0,240,706,667), (240,260,575,562), (260,264,551,549)]:
        aa,bb = Q(a,1000),Q(b,1000)
        assert L(2,bb)>Q(l,1000)>Q(u,1000)>max(B(aa),B(bb))
        print("PASS w=2",aa,"to",bb,"L >",Q(l,1000),">",Q(u,1000),">= B")
    y = Q(1,5)
    assert p_first(4,y)<y*y/(1+y)
    assert U(2*y) < Q(53,50)
    assert L(4,y)>Q(4,15)*Q(53,50)**2
    print("PASS w=4 with L(1/5) =",L(4,y),">", Q(4,15)*Q(53,50)**2)


def test_large():
    assert 1/(1+Q(19,11)**6)>Q(1,32)>Q(4,5)**2/(6*(6+Q(4,5)))
    z = Q(4,5)/(6+Q(4,5))
    assert 6*z*(2-z)==Q(384,289)>Q(36,35)*Q(53,50)**2
    print("PASS w>=6 at the comparison endpoints")


if __name__=="__main__":
    short_tail()
    test_small()
    test_large()
