"""Absolute and signed masses on the simplex.  Only prints use floats."""
from fractions import Fraction as Q
from math import factorial as fac, isqrt, comb
from functools import lru_cache

P = Q('3.141592653589793238462643383279')
P1 = P+Q(1,10**30)
L = Q('0.693147180559945309417232121458')
L1 = L+Q(1,10**30)
ONE=Q(1)

def atan_bounds(x):
    t=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(32))
    return t,t+x**65/65

def initial():
    a,b=atan_bounds(Q(1,5))
    c,d=atan_bounds(Q(1,239))
    assert P < 16*a-4*d < 16*b-4*c < P1
    t=2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(36))
    assert L<t<t+2*Q(9,8)/3**73<L1

@lru_cache(None)
def eta(n):
    # eta(s)=sum_{j>=0} 2^{-j-1} sum_{i=0}^j (-1)^i C(j,i)/(1+i)^s.
    # Each inner sum is in (0,1] by the gamma integral.
    t=sum(Q((-1)**i*comb(j,i), 2**(j+1)*(i+1)**n) for j in range(100) for i in range(j+1))
    return t,t+Q(1,2**100)

def scale(x,c):
    a,b=x
    return (a*c,b*c) if c>=0 else (b*c,a*c)

def plus(x,y):
    return x[0]+y[0],x[1]+y[1]

def times(x,y):
    v=[a*b for a in x for b in y]
    return min(v),max(v)

def pi_power(n):
    return (P**n,P1**n)

def cosine(m,s):
    # sum_{h>=1} int_0^pi u^m cos(hu)du / h^s
    if m==0:
        return Q(0),Q(0)
    a=scale(times(pi_power(m-1),eta(s+2)),-m)
    if m==1:
        return plus(a,scale(eta(s+2),-1/(ONE-Q(1,2**(s+1)))))
    return plus(a,scale(cosine(m-2,s+2),-m*(m-1)))

def J(n,r):
    # int_0^pi u^n cot(u/2)^r du
    assert n>=r>=0
    if r==0:
        return scale(pi_power(n+1),Q(1,n+1))
    if r==1:
        return plus(scale(times(pi_power(n),(L,L1)),2),scale(cosine(n-1,1),2*n))
    return plus(scale(J(n-1,r-1),Q(2*n,r-1)),scale(J(n,r-2),-1))

def signed_magnitude(r,k):
    assert k>r and (k-r)%2==1
    a,b=J(k-1,r)
    assert 0<a<=b
    return a/(P1*fac(k-1)),b/(P*fac(k-1))

def isqrt_up(x,unit=10**18):
    return Q(isqrt(x.numerator*unit*unit//x.denominator)+1,unit)

def cs(r,k,degree=54,den=10**12):
    a=Q(2*r,k)
    assert 0<a<=1
    # Coefficients of ((1+v)^a-(1-v)^a)/(2^a v).
    # Replace all coefficients below the last by lower bounds.
    # Assign the leftover mass to the last coefficient.
    lo,hi=den,2*den
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k <= 2**(k-2*r)*den**k:
            lo=mid
        else:
            hi=mid
    val=Q(lo)*a
    poly=[]
    for j in range(degree):
        poly.append(int(val))
        val*= (a-2*j-1)*(a-2*j-2)/((2*j+2)*(2*j+3))
    poly.append(den-sum(poly))
    assert min(poly)>=0
    x=[1]
    for _ in range(k):
        y=[0]*(len(x)+len(poly)-1)
        for i,u in enumerate(x):
            for j,v in enumerate(poly):
                y[i+j]+=u*v
        x=y
    integral=sum(Q(h,k-r+2*i) for i,h in enumerate(x))/den**k
    z=P*a/2
    sn=sum((-1)**i*z**(2*i+1)/fac(2*i+1) for i in range(10))
    assert 0<sn
    norm=(2**r*fac(r)/(P*fac(k)))**2*(P1/(a*sn))**k*2*integral/fac(2*r-1)
    return isqrt_up(norm)

def bigtail(r,K):
    # For a>=1/2, J_abs(a)<=1/a. For a<=1/2,
    # J_abs(a)<=2+(4/pi) log(1/(2a)).
    # exp(pi*r/2) < 5^r since pi/2 < log 5.
    assert P1/2 < 2*sum(Q(2,3)**(2*i+1)/(2*i+1) for i in range(6))
    q=4/(P*r)
    assert q<1 and K>r
    small=5**r/P*q**K/(1-q*q)
    large=r/P*2**K/(fac(K)*(K-r))/(1-Q(4,(K+1)*(K+2)))
    return small+large

def masses(r,K):
    assert K>=r+9 and (K-r)%2
    aa=0
    for k in range(r+5,K,2):
        aa+=cs(r,k)
    big=bigtail(r,K)
    plusminus=(Q(0),Q(0))
    for j in range(6):
        term=signed_magnitude(r,r+5+2*j)
        plusminus=plus(plusminus,scale(term,(-1)**j))
    lower=plusminus[0]
    upper=plusminus[1]+signed_magnitude(r,r+17)[1]
    neg=signed_magnitude(r,r+3)
    # Sum of positive parts of the k>=r+5 tail, including the sieve factor.
    err=Q(5,3)*(aa+big+upper)
    extra=neg[1]-lower
    print('r',r,'K',K,'Cauchy',float(aa),'Laplace tail',float(big),
          'signed',float(lower),float(upper))
    print('loss',float(err),'extra',float(extra),'combined',float(err+extra))
    return err,extra,neg[0]-upper,aa+big,lower,upper

def check():
    initial()
    inputs=[
        (2,17,'0.26724','0.12765465','0.12765466','0.28800'),
        (3,20,'0.01980','0.03667154','0.03667155','0.04855'),
        (4,19,'0.002309','0.00928984','0.00928985','0.01068'),
        (5,18,'0.000299','0.00210092','0.00210093','0.00228')]
    for r,K,e,d0,d1,A in inputs:
        error,du,dl,abs_tail,_,_=masses(r,K)
        assert error<Q(e) and Q(d0)<dl<=du<Q(d1)
        assert abs_tail+signed_magnitude(r,r+3)[1]<Q(A)
    assert Q('7.00967')+Q('.002309') < 7+Q('.01199')
    assert Q('9.01168')+Q('.000299') < 9+Q('.01199')
    assert Q('7.00928985')*Q('1.00005') < Q('7.00967')
    assert Q('9.00210093')*Q('1.00106') < Q('9.01168')
    print('All moment bounds verified with rational arithmetic.')

if __name__=='__main__':
    check()
