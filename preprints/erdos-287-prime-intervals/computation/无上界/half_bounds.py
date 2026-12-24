"""Rational bounds for the signed divisor test in 半区间的莫比乌斯和.md.
No use of floating-point rounding for assertions or bounds.
"""
from fractions import Fraction as Q
from math import factorial, comb


def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def polynomial(a,n):
    """Degree-n approximation for 1/(a+t), 0<=t<=1-5a.
    P(t) = (1-(1-(a+t)/m)^(n+1))/(a+t).
    """
    e=1-5*a
    m=a+e/2
    h=e/(2*m)
    p=[Q(1,m)]
    for i in range(n):
        p=multiply(p,[h,-1/m])
        p[0]+=1/m
    return p,h**(n+1)


def simplex(p,k):
    """Integrate product P(t_i) over sum t_i=s. Return coefficients in s."""
    u=[factorial(i)*w for i,w in enumerate(p)]
    r=[1]
    for _ in range(k):
        r=multiply(r,u)
    return [Q(0)]*(k-1)+[x/factorial(j+k-1) for j,x in enumerate(r)]


def value(c,t):
    v=Q(0)
    for x in reversed(c):
        v=v*t+x
    return v


def shift(c,a):
    return [sum(c[j]*comb(j,i)*a**(j-i) for j in range(i,len(c))) for i in range(len(c))]


def fifth(a,n):
    """Integral of 6-2*j and an upper bound on its negative part for k=5.
    j counts pairs with sum greater than 1/2.
    """
    assert Q(1,7)<=a<=Q(1,5)
    if a==Q(1,5): return Q(0),Q(0),Q(0)
    e=1-5*a
    p,err=polynomial(a,n)
    full=value(simplex(p,5),e)/120
    h=Q(1,2)-2*a
    g=e-h
    # One named pair with sum > 1/2 by t. Integrate 0 <= t <= g.
    # Pair slack h+t and triple slack g-t.
    pairs=Q(0)
    if g>0:
        u=shift(simplex(p,2),h)
        v=simplex(p,3)
        pairs=sum(x*y*g**(i+j+1)*Q(factorial(i)*factorial(j),factorial(i+j+1))
                  for i,x in enumerate(u) for j,y in enumerate(v))/120
    assert full>0 and 0<=pairs<=full
    lo=6*full/(1+err)**5-20*pairs/(1-err)**5
    hi=6*full/(1-err)**5-20*pairs/(1+err)**5
    neg=Q(10,120)*max(Q(0),g)**4/(18*a**4*(1-4*a))
    return lo,hi,neg


def logbounds(v):
    """Rational bounds for log v for v>=1 via the atanh series."""
    z=(v-1)/(v+1)
    assert 0<=z<=Q(1,2)
    n=20
    t=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return t,t+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def triple(a,steps=2048):
    """Integrate over the balanced three-factor region; min exponent x.
    The integrand decreases on [1/4,1/3]. On [a,1/4] the logarithm
    increases and the denominator x(1-x) increases.
    """
    lo=hi=0
    s=10**22
    for left,right in ((a,Q(1,4)),(Q(1,4),Q(1,3))):
        if left>=right:continue
        dx=(right-left)/steps
        def heights(x):
            t=max(x,Q(1,2)-x)
            return logbounds((1-x-t)/t)
        last=heights(left)
        for i in range(steps):
            x=left+i*dx
            y=x+dx
            v=heights(y)
            lo+=int(s*dx*min(v[0],last[0])/(y*(1-y)))
            hi+=int(s*dx*max(v[1],last[1])/(x*(1-x)))+1
            last=v
    return Q(lo,s),Q(hi,s)


def interval(x,digits=8):
    n=10**digits
    assert x>=0
    return f"{int(x*n)//n}.{int(x*n)%n:0{digits}d}"


def check(a,n=16,steps=2048):
    lo,hi,neg=fifth(a,n)
    tri_lo,tri_hi=triple(a,steps)
    ref_lo=1-2*tri_hi+lo
    ref_hi=1-2*tri_lo+hi
    cost=Q(10,3)*(hi+neg)
    classical=4*(hi+neg)
    print('nu',a,'scalars floored at 8 decimals')
    print('T3',interval(tri_lo),interval(tri_hi),'H5',interval(lo),interval(hi),
          'neg',interval(neg))
    print('model',interval(ref_lo),interval(ref_hi),'thresholds',interval(cost),interval(classical))
    return ref_lo,ref_hi,cost,classical

if __name__=='__main__':
    for a,low,high,level,bv in (
        (Q(3,20),883,890,846,1015),
        (Q(19,125),961,968,729,875),
        (Q(1,6),1636,1642,175,210),
        (Q(1,5),3619,3624,0,0)):
        lo,hi,cost,classical=check(a)
        assert Q(low,10000)<lo<=hi<Q(high,10000)
        assert 0<=cost<=Q(level,10000)<lo
        assert 0<=classical<=Q(bv,10000)
        if a==Q(3,20):
            assert Q(19,20)*lo<cost<Q(24,25)*lo
        else:
            assert classical<lo
    print('Rational checks passed.')
