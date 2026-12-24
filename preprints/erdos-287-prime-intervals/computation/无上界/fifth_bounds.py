"""Directed rational bounds used in 三分之一条件.md.

Separate C programs verify the input bounds for each integral.
They do not verify the analytic distribution theorem or the parity hypothesis.
"""
from fractions import Fraction as F
from bounds import j2, j3
from six_bounds import initial, lower
from extend_bounds import saved

SCALE = 10**12
K1, K2 = F(3247,1000), F(326,100)
A, B = F(274,1000), F(278,1000)
G3, G5 = F(66,1000), F(27,1000)
CUTS = ((F(302,1000),K1), (F(1,3),K2))


def check_switched(nums):
    assert len(nums)==15
    for i,n in enumerate(nums):
        k=K1 if 274+4*i<302 else K2
        assert F(10,3)-F(n,SCALE)<k


def cost(a,b,degree):
    assert A<=a<=b<=F(1,3) and degree in (2,3)
    s=F(0)
    for end,k in CUTS:
        r=min(b,end)
        if a<r:
            s+=k*j2(a,r) if degree==2 else k*j3(a,r)-saved(a,r,k)
            a=r
    assert a==b
    return s


def main():
    assert F(429900205415285,6480000000000000)>G3
    assert F(1488454392328476,22500000000000000)>G3
    assert F(27021878803,SCALE)>G5
    assert F(28117766315,SCALE)>G5
    assert F(27725494349,SCALE)>G5
    # Minimum improvement in each band of nu for both codes.
    assert F(10,3)-F(87069773429,SCALE)<K1
    assert F(10,3)-F(73566907860,SCALE)<K2
    start=initial()+G3+G5
    r=lower(start,A)
    t=cost(A,F(1,3),3)
    assert r>F(7107,10000) and t<F(2365,10000)
    gap=F(7107,10000)/3-F(2365,10000)
    assert gap==F(1,2500)
    m=lower(start,B)
    u,v=F(307,1000),F(304,1000)
    rough=m-cost(B,u,2)-cost(B,u,3)
    two=m-cost(B,v,2)-cost(B,F(1,3),3)
    assert rough>F(24,10000) and two>F(27,10000)
    for name,x in [('R(.274) lower',r),('C3(.274) upper',t),('C3/R upper',t/r),
                   ('odd margin lower',gap),('R(.278) lower',m),
                   ('R(.307) lower',rough),('P2(.304) lower',two)]:
        print(f'{name:22} {float(x):.12f}')


if __name__=='__main__':
    main()
