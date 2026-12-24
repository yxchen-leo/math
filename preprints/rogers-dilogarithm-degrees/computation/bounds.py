"""Rational arithmetic for the numerical constants used in the volume estimates."""
from fractions import Fraction as Q
from math import factorial

def lowerlog(r):
    assert r>=1
    s=(r-1)/(r+1)
    return 2*sum(s**j/j for j in range(1,40,2))

def lowerexp(r):
    assert r>0
    return sum(r**j/factorial(j) for j in range(17))

def verify():
    # At rho, bound sqrt(3) from above by 26/15. Dirichlet's tail bound
    # uses the maximum absolute consecutive partial sum of the sine terms.
    assert Q(26,15)**2>3
    a=(0,1,1,0,-1,-1)
    c=sum(Q(a[i%6],i*i) for i in range(1,19))
    assert c>0 and c*Q(13,15)+Q(2,19**2)<Q(51,50)
    h=Q(1,7)
    delta=Q(4,5)
    u=delta-h
    L2=lowerlog(Q(2))
    assert (4*L2-delta**2/4)/(7+delta/2)>Q(17,50)
    H=u*lowerlog(delta/u)+h*lowerlog(delta/h)
    assert H-u*h*delta/4>Q(17,50)
    A=Q(1,4)+h*h
    assert A<Q(521,1000)**2
    assert lowerlog(Q(1000,521))>Q(13,20)
    assert (Q(3,4)-h*h)**6>27*A**4
    assert Q(51,50*13)<Q(17,200)
    # q >= 8. Both upper bounds decrease for L >= 26/5.
    v=Q(26,5)
    c=lowerexp(7*v/8)
    assert Q(22,7)*(1+v)/(8*(c-1))<Q(1,25)
    assert 36*(1+v)**3<9*c*c
    # Small angles.
    t=Q(1,10)
    assert 1-t*t/6>Q(99,100)
    assert Q(2,3)*Q(99,100)**2>Q(1,2)
    assert Q(2,3)<Q(99,100)**2
    assert Q(99,200)*(4*L2-t*t/4)>1
    assert Q(99,200)*Q(1,4)>Q(1,9)
    print('all strict bounds passed, rational arithmetic')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    verify()
