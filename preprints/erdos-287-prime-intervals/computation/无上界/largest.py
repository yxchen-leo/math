"""Effective improvement from using the largest of three prime factors."""
from bounds import F, lo, j2, j3
from six_bounds import lower, initial


def improve(a,b=F(1,3),n=2400):
    # On u in [x,y] keep only the common interval of t's. The inner
    # density is 1/(u*t*(1-u-t)) >= 1/(y*t*(1-x-t)).
    assert F(1,4)<a<b<=F(1,3)
    ans=0
    cap=10**14
    for i in range(n):
        x=F(5*n+i,15*n)
        y=F(5*n+i+1,15*n)
        level=min(1-y,(2+3*x)/5)
        left=max(a,1-2*x)
        right=min(b,(1-y)/2)
        if left>=right or level<=F(3,5):
            continue
        z=(right-left)*(1-x)/(left*(1-x-right))
        assert 0<z<1
        w=z/(2+z)
        # Three terms of the atanh expansion, rounded only at the end.
        log=2*w*(1+w**2/3+w**4/5)
        piece=(F(10,3)-2/level)*log/(y*(1-x))
        ans+=(cap*piece)//1
    return F(ans,15*n*cap)


def main():
    base=initial()+F(478,10000)
    a=F(27,100)
    b=F(274,1000)
    d=F(281,1000)
    u=F(3041,10000)
    v=F(3005,10000)
    ga,gb,gd,gu=improve(a),improve(b),improve(d),improve(d,u)
    assert ga>F(46,10000) and gb>F(429,100000)
    assert gd>F(36,10000) and gu>F(23,10000)
    ua=F(10,3)*j3(a)-ga
    ub=F(10,3)*j3(b)-gb
    assert ua<F(2734,10000) and lower(base,a)>F(7575,10000)
    assert ub<F(23892,100000) and lower(base,b)>F(66558,100000)
    assert F(361,1000)*F(7575,10000)>F(2734,10000)
    assert F(359,1000)*F(66558,100000)>F(23892,100000)
    m=lower(base,d)
    rough=m-F(10,3)*(j2(d,u)+j3(d,u))+gu
    two=m-F(10,3)*(j2(d,v)+j3(d))+gd
    assert rough>F(7,10000) and two>F(9,10000)
    for name,value in [('gain(.270)',ga),('gain(.274)',gb),('gain(.281)',gd),
                       ('gain(.281,.3041)',gu),('C3(.270) upper',ua),('C3(.274) upper',ub),
                       ('odd marginal(.274)',F(359,1000)*F(66558,100000)-F(23892,100000)),
                       ('R(.3041) lower',rough),('P2(.3005) lower',two)]:
        print(f'{name:24} {float(value):.12f}')


if __name__=='__main__':
    main()
