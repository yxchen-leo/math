"""One-sided constants for large least factors of composite 2*q-1."""
from bounds import F, lo, j3


def main():
    a,b,z=F(2001,10000),F(200104,10**6),F(195,1000)
    assert z<a<b<F(1,4) and 5*a>1
    assert 2*z<(1-b)/2<(1-a)/2<4*z
    assert (1-b-b)/b>2
    m4=4/(1-a)*lo(((1-b)/2-z)/z)-F(19,10)*(1/z-1/b)
    assert m4>F(28,100000)
    x4=m4*lo(b/a)
    assert x4>F(5,10**9)
    a,b=F(185,1000),F(1852,10000)
    D=F(3,5)
    c=a/(1-a)
    assert 6*a>1 and 3*b<D and 2*b<D-b<D-a<4*a
    assert F(1,5)<c<F(1,4)
    v3=j3(c)
    v4=(1-4*c)**3/(24*6*c**4)
    m3=2/(D-a)*lo((D-2*b)/b)-F(10,3)/(1-b)*(v3+v4)
    x3=m3*lo(b/a)
    assert m3>F(17,1000) and x3>F(18,10**6)
    for k,y in [('4 factor margin',m4),('4 factor lower',x4),('3 factor margin',m3),
                ('3 factor lower',x3)]:
        print(f'{k:20} {float(y):.14f}')


if __name__=='__main__':
    main()
