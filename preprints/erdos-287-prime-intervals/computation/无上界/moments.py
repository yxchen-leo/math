"""Finite examples for the reflection formula and multiplicative sign.
The algebra tests on integer weights are exact. Decimal values of normalized
moments are numerical comparisons, not part of the sign certificate.
"""
from array import array
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, log, sinh, sin, prod, factorial
from pair_gaps import primes

C=0.6601618158468696  # for display only


def least_factors(n):
    # Table for odd r<2*n.  A zero marks a prime (or 1).
    assert n<=10**8
    f=array('H',[0])*n
    for r in range(3,isqrt(2*n-1)+1,2):
        if not f[r//2]:
            start=(r*r)//2
            size=(n-1-start)//r+1
            # Reversing the overwrite order is unnecessary. Any prime
            # divisor works here because we factor the cofactor as well.
            f[start::r]=array('H',[r])*size
    return f


def factors(f,n):
    assert n>0 and n%2==1
    a=[]
    while n>1:
        r=f[n//2] or n
        assert n%r==0
        a.append(r)
        n//=r
    return sorted(a)


def subset_weights(u):
    a=[(0,1)]
    for x in u:
        a.extend([(v+x,-sign) for v,sign in a])
    return a


def cut(a,x):
    return sum((x-u)*sign for u,sign in a if u<x)


def exact_tests():
    # All multiplicities allowed, with positive integer surrogates for logs.
    # Duplicate factors really are treated as separate positions.
    a=least_factors(7000)
    for n in range(3,14000,2):
        rr=factors(a,n)
        assert prod(rr)==n
        xs=[v.bit_length() for v in rr]
        tot=sum(xs)
        terms=subset_weights(xs)
        assert len(terms)==2**len(xs)
        vals=[cut(terms,x) for x in range(tot+1)]
        for x in range(tot+1):
            y=(3*x+2)%(tot+1)
            assert vals[tot-x]**2-vals[x]**2==(tot*(tot-2*x) if len(xs)==1 else 0)
            assert vals[tot-x]*vals[tot-y]-vals[x]*vals[y]==(tot*(tot-x-y) if len(xs)==1 else 0)
            assert (vals[tot-x]-vals[tot-y])**2==(vals[x]-vals[y])**2
    Q=Fraction
    # Coefficients of the two signed simplex sums through degree 16.
    row=[Q(1)]
    for m in range(1,17):
        row=[((row[k] if k<m else 0)*(m-1)+(row[k-1] if k else 0))/m for k in range(m+1)]
        assert sum(row)==1
        assert sum(c*(-1)**k for k,c in enumerate(row))==(-1 if m==1 else 0)
        assert row[1]==Q(1,m)
    assert Q(1,180)+Q(1,5040)+Q(2,factorial(9))*Q(110,109)<Q(576,100000)
    odds=sum(4*(2*m-2+Q(1,6))*(Q(1,2)-Q(1,m))/factorial(2*m-1) for m in (3,4))
    assert odds+Q(20,factorial(9))/(1-Q(6,550))<Q(25,1000)
    assert Q(11,12)*Q(71864,10**7)-Q(576,10**5)>Q(8,10000)
    assert Q(11,12)*Q(237,10000)+Q(1087,1000)<Q(111,100)
    for v,t in [(Q(1,10),172),(Q(11,100),204),(Q(12,100),237)]:
        z=v*(Q(999,1000)-v)
        assert z*z*(1+(Q(999,1000)**2-2*z)/12)>Q(t,20000)
    print('Integer reflection and rational constant checks passed.')


def experiment(n,f,is_prime):
    l=log(n)
    x,y=l/10,l/5
    lx=log(2*n)
    A=C*n/l**2
    small=large=gain=odd=even=first=pos=sharp=0.0
    b=qcount=sf=0
    counts=[0,0,0,0]
    for q in range(n//2+1,n+1):
        if not is_prime[q]: continue
        qcount+=1
        p=2*q-1
        rr=factors(f,p)
        k=len(rr)
        counts[min(k,4)-1]+=1
        u=[log(r) for r in rr]
        v=prod(4*sinh(t/(2*lx))**2 for t in u)
        pos+=prod(4*sin(t/(2*lx))**2 for t in u)
        if k==1:
            first+=v
            b+=1
        elif k%2:
            odd+=v
        else:
            even+=v
        if len(set(rr))!=k: continue
        sf+=1
        terms=subset_weights(u)
        t=log(p)
        g=log(q)
        c=cut(terms,x)
        d=cut(terms,y)
        r=cut(terms,t-x)
        s=cut(terms,t-y)
        expected=t*(t-x-y) if k==1 else 0
        assert abs(r*s-c*d-expected)<1e-8
        assert abs((r-s)**2-(c-d)**2)<1e-8
        small+=g*c*d
        large+=g*r*s
        gain+=g*expected
        sharp+=g*sum(sign for z,sign in terms if z<=x)**2
    assert abs(large-small-gain)<2e-9*max(gain,n)
    print(n,qcount,*counts,sf,*(f'{v:.8f}' for v in
        [b/A,first/A,even/A,odd/A,(even-first-odd)/A,pos/A,small/(C*n*l),large/(C*n*l),sharp/n]),sep=',',flush=True)


if __name__=='__main__':
    if not __debug__: raise ValueError('Run without -O')
    ap=ArgumentParser()
    ap.add_argument('--decade',type=int,choices=range(4,9),default=6)
    o=ap.parse_args()
    exact_tests()
    mx=10**o.decade
    f=least_factors(mx)
    p=primes(mx)
    print('N,primes,k1,k2,k3,k4plus,squarefree,B/A,E1/A,even/A,oddTail/A,T/A,imag/A,small,large,sharp/N')
    for i in range(4,o.decade+1): experiment(10**i,f,p)
