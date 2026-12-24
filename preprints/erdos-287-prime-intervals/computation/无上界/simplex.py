"""Integer-only lower certificate for Polymath8b's enlarged simplex criterion.

The test vector is on the direct sum of k copies of the (k-1)-simplex.
No quadrature or floating point enters the proof. The arrays below are
arbitrary integer data. Only the final sign needs to be checked.
"""
from math import comb, factorial
from fractions import Fraction

K=50
J=1024
D=82

# Knots for (5+j)*f[j] and h[j] on this particular grid.
TABLE=[
(0,50000,10000),(2,51015,10286),(5,51894,10669),(10,52755,11234),
(16,53439,11833),(25,54210,12632),(36,54986,13496),(50,55856,14472),
(66,56766,15458),(82,57607,16334),(100,57987,17209),(125,58349,18254),
(150,58560,19127),(185,58646,20091),(220,58518,20782),(260,58138,21266),
(300,57523,21451),(350,56438,21296),(410,54676,20606),(480,51978,19210),
(560,48029,17011),(650,42490,14044),(750,35128,10527),(850,26916,7195),
(950,18643,4396),(1024,13000,2800)]


def interpolate():
    f,h=[],[]
    for (a,u,v),(b,w,z) in zip(TABLE,TABLE[1:]):
        for i in range(a,b):
            f.append((20*((b-i)*u+(i-a)*w))//((b-a)*(5+i)))
            h.append(((b-i)*v+(i-a)*z)//(b-a))
    assert len(f)==len(h)==J
    return f,h


def power(p,m):
    """First len(p) coefficients of p(z)^m via p Q' = m p' Q."""
    out=[p[0]**m]
    for r in range(1,len(p)):
        t=sum(((m+1)*j-r)*p[j]*out[r-j] for j in range(1,r+1))
        b,c=divmod(t,r*p[0])
        assert c==0 and b>0
        out.append(b)
    return out


def moments(m):
    """Integrals of u², u(1-u), (1-u)² on cells of the Irwin-Hall law.

    For r <= Z < r+1 put u=r+1-Z. All entries scaled by (m+2)!.
    """
    out=[]
    for r in range(m):
        p=u=w=0
        for j in range(r+1):
            a=r-j
            sign=(-1)**j*comb(m,j)
            z=[sign*((a+1)**(m+b)-a**(m+b))*m*(m+1)*(m+2)//(m+b)
               for b in range(3)]
            p+=z[0]
            u+=(a+1)*z[0]-z[1]
            w+=(a+1)**2*z[0]-2*(a+1)*z[1]+z[2]
        out.append((w,u-w,p-2*u+w))
    unit=factorial(m+2)
    assert min(min(x) for x in out)>0
    assert [sum(x) for x in zip(*out)]==[unit//3,unit//6,unit//3]
    return out


def weights(f,m):
    """Cell moments of slack J-sum(x_j) in grid units, scaled by (m+2)!."""
    p=power([a*a for a in f],m)
    z=moments(m)
    for i in range(len(f)):
        t=len(f)-1-i
        yield tuple(sum(p[t-r]*z[r][j] for r in range(min(m,t+1))) for j in range(3))


def cross(f,h,i,d):
    """Twice the coefficients of the two-coordinate integral polynomial."""
    a=[f[j]*h[i-j] for j in range(i+1)]
    b=[f[j]*h[i-1-j] for j in range(i)]+[0]
    pa=[0]
    pb=[0]
    for x,y in zip(a,b):
        pa.append(pa[-1]+x)
        pb.append(pb[-1]+y)
    aa=ab=bb=0
    for j in range(i+1):
        e=i+d-j
        l=min(e,i+1)
        aa+=a[j]*(2*pa[l]+(a[e] if e<=i else 0))
        ab+=4*a[j]*pb[l]
        bb+=b[j]*(2*pb[l]-(b[e-1] if e-1<=i else 0))
    return aa,ab,bb


def certificate(k,j,d,f,h):
    assert k>=3 and 0<d<j and len(f)==len(h)==j
    n=k-1
    den=diag=off2=0
    for i,(a,b,c) in enumerate(weights(f,n)):
        count=a+2*b+c
        den+=h[i]**2*count
        diag+=h[i]**2*((i+d)*count+a+b)
    for i,w in enumerate(weights(f,n-1)):
        u=cross(f,h,i,d)
        off2+=sum(x*y for x,y in zip(w,u))
    # Common units: (n+2)! times the integral in grid units.
    return Fraction(2*diag+n*(n+2)*off2,(2*j+d)*den)


def main():
    f,h=interpolate()
    m=certificate(K,J,D,f,h)
    print('k',K,'epsilon',Fraction(D,2*J+D),'lower bound truncated at 12 digits',
          int(m*10**12),'* 10^-12')
    assert m>4
    print('Strict variational inequality verified over the rationals.')


if __name__=='__main__':
    main()
