"""Rational arithmetic checks for signed common-center quadruples."""
from fractions import Fraction as F
from math import gcd
from random import Random
from verify_center import sigma,trace


def pow2(c):
    return F(1<<c) if c>=0 else F(1,1<<-c)


def digit_sum(x,left=False):
    """Weighted sum of all digits, using a repeating expansion for odd tail."""
    n,d=x.numerator,x.denominator
    j=0
    while not d&1:
        d>>=1
        j+=1
    base,tail=divmod(n,d)
    if left and tail==0:
        base-=1
        tail=d
    p=1
    while (2**p-1)%d:
        p+=1
    m=(1<<p)-1
    digits=tail*m//d
    weighted=sum((p-i)<<i for i in range(p) if digits>>i&1)
    small=(F(weighted)+p*F(tail,d))/m
    z=F(sigma(base))-small
    return (z-j*F(n,d))/(1<<j),p


def nearby(A,B,c,C):
    X=F(B*B,2*A)
    d=2*A*C-(1<<c)*B*B
    assert d
    j=(2*abs(d)-1).bit_length()
    lam=F(sigma(C)-2,C)
    q=lam.denominator
    anum=A//gcd(A,B*B)
    s,p=digit_sum(X,left=d<0)
    assert p<=anum
    gap=abs(s-(lam-c)*X)
    assert gap>=F(1,2*q*anum*((1<<p)-1))
    if j<c:
        Delta=F(d,2*A)
        assert (1<<c)*gap<=abs(lam-j)*abs(Delta)+2+(1<<(j+1))
        return True
    return False


def rational_checks():
    rng=Random(177356)
    total=close=0
    for _ in range(12000):
        A=rng.randrange(1,180,2)
        B=rng.randrange(1,180,2)
        c=2*rng.randrange(1,100)
        C=2*(((B*B)<<(c-2))//A)+1
        C+=2*rng.randrange(0,100)*rng.choice([-1,1])
        if C<1:
            continue
        close+=nearby(A,B,c,C)
        total+=1
    print("rational lower and upper bounds:",total,close)
    for _ in range(10000):
        C=rng.choice([1,3])
        B=rng.randrange(1,10000,2)
        c=2*rng.randrange(1,50)
        X=F((B*B)<<c,2*C)
        A=int(X)+rng.randrange(1,5)
        s,_=digit_sum(X)
        lo=F(c)+F(2*sigma(B),B)-F(11 if C==3 else 3,3)
        assert X*lo<=s<=sigma(A)
    print("digit multiplication and integer upper bounds:",10000)


def check(g,h,k,A,B,C,y,u,v,T):
    m2=T-k
    m1=m2-h
    m0=m1-g
    assert 1<=A<1<<g and 1<=B<1<<h and 1<=C<1<<k
    assert A&B&C&1
    assert (y<<g)==m1*A-sigma(A)+u
    assert (u<<h)==m2*B-sigma(B)+v
    assert (v<<k)==T*C-sigma(C)+2
    Z=F(y<<g,A)
    assert Z==F(u<<h,B)==F(v<<k,C)
    q=Z.denominator
    lam=T-Z
    H1=F(v,B)
    H2=F(u,A)
    P=2*H1-H2
    c=k-h
    assert u==pow2(c)*F(v*B,C)
    assert (v*B)%C==0
    assert P==c+2*F(sigma(B),B)-F(sigma(A),A)-lam
    assert P
    if c<=0:
        assert abs((A*C<<(1-c))-B*B)==B*B*abs(P)/H2
    else:
        assert not (c&1)
        d=2*A*C-(B*B<<c)
        assert abs(d)>=2*q*q
        assert d*H1==A*C*P
        if A<=200:
            nearby(A,B,c,C)
    return m0,m1,m2,T


def families():
    total=steps=0
    for c in range(6,15,2):
        for C in (1,3):
            if C==1:
                A=(1<<(c-1))+1
                v=(3*(1<<(c-1))+c+2)//2
                k=v-2
            else:
                A=((1<<c)+2)//6
                v=k=3*(c*A-sigma(A))//2
            h=k-c
            g=2*(k//4)
            Z=(v//C)<<k
            T=Z+(-2 if C==1 else 0)
            u=(v//C)<<c
            y=(v//C)*A<<(k-g)
            points=check(g,h,k,A,1,C,y,u,v,T)
            if c<=12:
                steps+=trace(points,[y,u,v,2],True,equality=C==3)
            total+=1
            print("C,c,k,u/log(T)^2 using floor log:",C,c,k,round(u/(T.bit_length()-1)**2,6))
    print("quadruples and direct modulo steps:",total,steps)


if __name__=="__main__":
    rational_checks()
    families()
