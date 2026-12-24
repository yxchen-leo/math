"""Rational one-sided bounds for the weighted pair estimate.
Riemann sums use fixed point integers with upwards log bounds and
downwards log bounds from the atanh series. No floats are required.
"""
from fractions import Fraction as Q
S=10**18
a=133500
b=206500
D=499999
X=10**6
M=131072


def series(n,d):
    # log(n/d), 1 <= n/d <= 2. Twice the atanh series, through degree 39.
    assert d<=n<=2*d
    w=(n-d)*S//(n+d)
    v=w*w//S
    t=w
    total=0
    for j in range(1,40,2):
        total+=t//j
        t=t*v//S
    return 2*total


def upper1():
    # (2/D)(1 + integral_0^(D/a-3) log(1+t)/(2+t) dt)
    u=D-3*a
    z=a*M
    high=0
    for j in range(1,M+1):
        n=u*j
        high+=((series(z+n,z)+200)*u+2*z+n-1)//(2*z+n)
    return Q(2*X*(S+high),S*D)


def lower2():
    # integral_a^b log((D-z-a)/a)/(z(D-z)) dz
    low=0
    for j in range(1,M+1):
        z=a*M+j*(b-a)
        dz=D*M-z
        low+=series(dz-a*M,a*M)*X*(b-a)*M//(z*dz)
    return Q(low,S)


def upper3():
    h=Q(series(b,a)+200,S)
    return Q(57*X**2,100*D*a)*(h-2+(h+2)*Q(a,b))


def main():
    assert 3*a<D<4*a and b<D-2*a and 2*b<D
    assert Q(X-3*b,b)>Q(100,57)
    assert sum(Q(57,100)**j/p for j,p in enumerate((1,1,2,6,24)))>Q(100,57)
    r=Q(2,41*3**41)*Q(9,8)
    assert r*S<1
    a1,a2,a3=upper1(),lower2(),upper3()
    for t in (a1,a2,a3,a1-a2+a3):
        print(t, t.numerator*10**9//t.denominator, '/ 10^9 (floor)')
    assert a1<Q(436690,10**5)
    assert a2>Q(50998,10**5)
    assert a3<Q(9543,10**5)
    assert a1-a2+a3<Q(395236,10**5)<Q(83,21)
    print('Strictly below 3.95236, hence below 83/21.')


if __name__=='__main__':
    main()
