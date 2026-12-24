"""Second exact evaluation of the enlarged simplex test.

It uses Eulerian polynomials for the masses and interpolates three
triangular sections per cell. No recurrence or clipping routine from
simplex.py is used in the independent integration.
"""
from fractions import Fraction
from itertools import accumulate
import simplex as s


def mul(a,b,N):
    """Integer polynomial multiplication, discarding degrees >= N."""
    if len(a)<len(b):
        a,b=b,a
    return [sum(a[i]*b[j-i] for i in range(max(0,j+1-len(b)),min(len(a),j+1)))
            for j in range(min(N,len(a)+len(b)-1))]


def cell_data(f,m):
    n=len(f)
    base=[v*v for v in f]
    z=[1]
    for bit in bin(m)[2:]:
        z=mul(z,z,n)
        if bit=='1':
            z=mul(z,base,n)
    e=[1]
    hs=[]
    # (1-z)^(k+1) sum_{v>=0} v^k z^v.
    for k in range(1,m+3):
        v=[0]+e+[0]
        e=[j*v[j+1]+(k+1-j)*v[j] for j in range(k+1)]
        if k>=m:
            w=mul(z,e,n+1)
            for _ in range(k-m+1):
                w=list(accumulate(w))
            hs.append(w)
    a,b,c=hs
    for t in range(n,0,-1):
        h0=(a[t]-a[t-1])*(m+1)*(m+2)
        h1=(b[t]-b[t-1]-(m+1)*a[t-1])*(m+2)
        h2=2*(c[t]-c[t-1])-2*(m+2)*b[t-1]-(m+2)*(m+1)*a[t-1]
        assert h0>h1>h2>0
        yield h0,h1,h2


def triangle(v,B):
    """Twice the integral below x+y=B on a unit grid."""
    p=[0]+list(accumulate(v))
    return sum(v[i]*(p[min(len(v),B-i)]+p[min(len(v),B-i-1)])
               for i in range(len(v)))


def cut(i,d,f,h):
    # Evaluate the quadratic cross section at 0, 1/2 and 1, scaled by 8.
    left=[f[j]*h[i-1-j] for j in range(i)]
    right=[f[j]*h[i-j] for j in range(i+1)]
    mid=[v for pair in zip(right,left) for v in pair]+[right[-1]]
    return (4*triangle(left,i+d),triangle(mid,2*(i+d)+1),
            4*triangle(right,i+d+1))


def compute(k,d,f,h):
    n=k-1
    a=b=c=0
    for i,(p,q,_) in enumerate(cell_data(f,n)):
        a+=h[i]**2*p
        b+=h[i]**2*((i+d)*p+q)
    for i,(p,q,r) in enumerate(cell_data(f,n-1)):
        x,y,z=cut(i,d,f,h)
        c+=x*(p-3*q+2*r)+y*(4*q-4*r)+z*(2*r-q)
    return Fraction(8*b+n*(n+2)*c,4*(2*len(f)+d)*a)


if __name__=='__main__':
    # With constant f=h=1 and d>=J the pair cutoff is redundant.
    # Mean diagonal is d+J/(n+1), off-diagonal 2nJ/(n+1).
    for n in (2,3,4,9):
        for j in (2,7,12):
            d=j
            t=compute(n+1,d,[1]*j,[1]*j)
            assert t==Fraction(2*(d*(n+1)+(2*n+1)*j),(n+1)*(2*j+d))
    f,h=s.interpolate()
    t=compute(s.K,s.D,f,h)
    assert t>Fraction(40031855,10**7)
    assert t==s.certificate(s.K,s.J,s.D,f,h)
    print('Independent integration yields exactly the same rational number.')
    print('Lower bound truncated at 15 digits:',int(t*10**15),'* 10^-15')
