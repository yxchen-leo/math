"""Certified upper-sieve constants for the mixed composite tests.
Run MidpointMass.py as well for the inputs concerning A_r.
"""
from RoughConstants import simplexes, Q
from MidpointMass import L, L1, initial


def check(m=160000):
    initial()
    a,b=simplexes(Q(5),m)
    vl,vh=[(r[1]+11*r[2])/19 for r in (a,b)]
    assert Q(10,57)*b[3] < Q('.003')
    assert Q(2,3)+L1/19 < Q('.70316') and L1 < Q('.69315')
    for t,K in ((Q('8.2'),4),(Q('10.7'),6)):
        l,h=simplexes(t,m)
        l1,h1=simplexes(t*3/5,m)
        l0,h0=simplexes(t/2,m)
        gh,gl=[Q(10,3)*sum(g[::2]) for g in [h1,l1]]
        hh,hl=[4*sum(g[::2]) for g in [h0,l0]]
        assert gl<=gh<hl<=hh
        if K==4:
            p1,p0,rh=Q('3.12765466')+vh,Q('3.12765465')+vl,Q('.70316')
            assert Q('3.43571')<p0<=p1<Q('3.43573')
            assert Q('1.085')*p1 < Q('3.729')
            ub,target,ratio=Q('3.729'),Q('12.172'),Q('.9921')
            x0,x1,xh=Q('12.26955'),Q('12.26965'),Q('15.90072')
        else:
            p1,p0,rh=Q('9.00210093'),Q('9.00210092'),Q('.69315')
            ub,target,ratio=Q('9.01168'),Q('45.074'),Q('.999995')
            x0,x1,xh=Q('45.07423'),Q('45.07452'),Q('54.08561')
        hmax=p1*gh+rh*(hh-gl)
        y0,y1=p0*sum(l[1:K]),p1*sum(h[1:K])
        print(t,K)
        print('G and H intervals',*[float(x) for x in (gl,gh,hl,hh)])
        print('one-side, upper, prediction',*[float(x) for x in (p0,p1,hmax,y0,y1)])
        print('threshold, relative to lower prediction',float(target),float(target/y0))
        assert x0 < y0 <= y1 < x1
        assert hmax < xh and xh - target < ub
        assert target < ratio*y0
    print('Passed exact comparisons.')


if __name__=='__main__':
    check()
