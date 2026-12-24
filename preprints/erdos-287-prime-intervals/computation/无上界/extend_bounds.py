"""Inequalities using the extended lower sieve and the improved upper sieve.

The unsigned analytic distribution estimates are assumptions of this
calculation. Membership counts or signed estimates are not proved here.
"""
from fractions import Fraction as F
from six_bounds import initial, lower
from bounds import j2, j3

GAIN = F(659, 10000)
SWITCH = F(26, 1000)
K = F(10, 3) - SWITCH


def saved(a, b=F(1,3), k=K, n=2400):
    """Extra saving beyond K J_3. Keep the better upper bound on each box."""
    assert F(1,4)<a<b<=F(1,3) and k <= F(10,3)
    total=0
    units=10**15
    for j in range(n):
        x=F(5*n+j,15*n)
        y=x+F(1,15*n)
        l=max(a,1-2*x)
        h=min(b,(1-y)/2)
        level=min(1-y,(2+3*x)/5)
        if l>=h or k*level<=2:
            continue
        z=(h-l)*(1-x)/(l*(1-x-h))
        assert 0<z<1
        w=z/(2+z)
        log=2*w*(1+w*w/3+w**4/5)
        total+=((k-2/level)*log*units)//(y*(1-x))
    return F(total,15*n*units)


def main():
    assert F(190056918385657,2880000000000000)>GAIN
    assert F(75017162719288,2880000000000000)>SWITCH
    assert F(429900205415285,6480000000000000)>GAIN
    assert F(169401704267243,6480000000000000)>SWITCH
    assert F(1488454392328476,22500000000000000)>GAIN
    assert F(587540918488445,22500000000000000)>SWITCH
    base=initial()+GAIN
    a=F(274,1000)
    b=F(281,1000)
    u=F(3052,10000)
    v=F(3018,10000)
    assert u==F(763,2500)
    ra=lower(base,a)
    ta=K*j3(a)-saved(a)
    m=lower(base,b)
    r=m-K*(j2(b,u)+j3(b,u))+saved(b,u)
    two=m-K*(j2(b,v)+j3(b))+saved(b)
    assert r>F(7,10000) and two>F(14,10000)
    assert ra>F(68368,100000) and ta<F(23836,100000)
    margin=F(349,1000)*F(68368,100000)-F(23836,100000)
    assert margin==F(24432,10**8)
    for name,x in [('R(.20) lower',base),('R(.274) lower',ra),('C3(.274) upper',ta),
                   ('C3/R(.274) upper',ta/ra),('odd margin',margin),('R(.281) lower',m),
                   ('R(.3052) lower',r),('P2(.3018) lower',two)]:
        print(f'{name:24} {float(x):.12f}')


if __name__=='__main__':
    main()
