"""One-sided rational inequalities for the analytic argument.

No floating-point comparisons are used in the proofs. The integral bound
uses the convexity proved in the accompanying notes.
"""
from fractions import Fraction as F


def log_bounds(x, terms=22):
    assert isinstance(x, F) and x >= 1
    y = (x-1)/(x+1)
    partial = 2*sum(y**(2*j+1)/(2*j+1) for j in range(terms))
    err = 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
    return partial, partial+err


def lo(x):
    return log_bounds(F(x))[0]


def hi(x):
    return log_bounds(F(x))[1]


def integrand(t):
    return log_bounds((1-2*t)/t, 10)[1]/(t*(1-t))


def j3(a, b=F(1,3), steps=128):
    assert F(9,50)<=a<=b<=F(1,3)
    # Rational trapezoid with upward-rounded ordinates.
    h = (b-a)/steps
    cap = 10**17
    def top(t):
        return F(-((-integrand(t)*cap)//1),cap)
    return h*((top(a)+top(b))/2+sum(top(a+j*h) for j in range(1,steps)))


def j2(a,b):
    assert 0<a<=b<=F(1,2)
    return hi((1-a)*b/(a*(1-b)))


def main():
    # Starting at 1/7 and, separately, a sharper start at 3/22.
    base = F(7,2)*lo(3)
    strong = F(44,13)*lo(F(10,3))-F(37,18)*hi(F(10,9))
    def lower(t, start):
        assert F(1,4)<=t<=F(2,7)
        return start-4*hi(2)-2*hi(3*t/(2-5*t))
    a = F(13,50)
    R = lower(a,base)
    T = F(10,3)*j3(a)
    assert R>F(856,1000)
    assert T<F(3763,10000)
    margin = F(11,25)*F(856,1000)-F(3763,10000)
    assert margin == F(17,50000)
    assert lower(a,strong)>F(869,1000)
    assert T<F(3762,10000)
    assert F(433,1000)*F(869,1000)-F(3762,10000)>F(1,20000)

    b = F(281,1000)
    u = F(149,500)
    v = F(293,1000)
    M = lower(b,strong)
    R2 = M-F(10,3)*(j2(b,u)+j3(b,u))
    P2 = M-F(10,3)*(j2(b,v)+j3(b))
    assert R2>F(1,100)
    assert P2>F(1,200)
    # More conservative bounds without the 3/22 refinement.
    assert lower(b,base)-F(10,3)*(j2(b,F(297,1000))+j3(b,F(297,1000)))>F(17,1000)
    assert lower(b,base)-F(10,3)*(j2(b,F(292,1000))+j3(b))>F(8,1000)
    # Independent quadratic character route.
    c = F(9,50)
    theta = F(249,500)
    j3c = j3(c)
    j5c = (1-5*c)**4/(120*24*c**5)
    gap = (lo((theta-c)/c)-j3c-j5c)/theta
    assert j3c < F(5602,10000) and j5c < F(184,10**6)
    assert gap > F(174,10000)
    vals = [('base(1/7) lower',base),('base(3/22) lower',strong),
            ('R(.260) basic lower',R),('R(.260) lower',lower(a,strong)),
            ('C3(.260) upper',T),('R(.281) lower',M),
            ('R(.298) lower',R2),('P2(.293) lower',P2),
            ('J3(.180) upper',j3c),('J5(.180) upper',j5c),
            ('character gap lower',gap)]
    for label,val in vals:
        print(f'{label:24} {float(val):.12f}')
    print('All one-sided rational inequalities passed.')


if __name__=='__main__':
    main()
