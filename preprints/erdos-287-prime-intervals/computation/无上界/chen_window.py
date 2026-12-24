"""Integer bounds for Chen's weight in the protected residue class.
All exponents are rational multiples of 1/30000.
Uses increasing and decreasing rectangle bounds for the inner integrals.
"""
from fractions import Fraction as Q
from functools import cache
A=30000
S=10**18
N=8192
DP=14997  # 0.4999


def log_unit(n,d):
    """Integer lower bound for S*log(n/d) in [1,2]. Error < 200."""
    assert d<=n<=2*d
    w=(n-d)*S//(n+d)
    v=w*w//S
    t=w
    res=0
    for j in range(1,40,2):
        res+=t//j
        t=t*v//S
    return 2*res


two=log_unit(2,1)
def lg(n,d):
    """S*log(n/d) with 1<=n/d<=8. Error < 800."""
    assert d<=n<=8*d
    k=0
    while n>2*d:
        d*=2
        k+=1
    return log_unit(n,d)+k*two


@cache
def table():
    # W(t)=int_0^t log(1+y)/(2+y) dy for 0<=t<=2
    lo=[0]
    hi=[0]
    old=0
    for i in range(1,2*N+1):
        v=lg(N+i,N)
        lo.append(lo[-1]+old//(2*N+i-1))
        hi.append(hi[-1]+(v+800)//(2*N+i)+1)
        old=v
    return lo,hi


def L(D,z):
    # f0(D/z)/z. Uses left rectangles for the second integral.
    assert 2*z<=D<=6*z
    end=(D-4*z)*N//z
    lo=table()[0]
    v=sum(lo[i]//(3*N+i) for i in range(end))
    return Q(2*A*(lg(D-z,z)+v),D*S)


def U(D,z,c):
    # Bound 1/(r*(D-r)) by the larger endpoint value.
    assert c<D and D-c>=z and D<=6*z
    hi=table()[1]
    v=0
    for i in range(N):
        t=z*N+i*(c-z)
        b=t+c-z
        den=min(t*(D*N-t),b*(D*N-b))
        j=max(0,((D-3*z)*N-t+z-1)//z)
        v+=A*(c-z)*N*(S+hi[j])//den+1
    return Q(v,S)


def switched(a,b,z,c):
    # d in [x^a,x^b], the second and third factors of the remainder
    # are >=x^c. Integrate z<=t<=1-a-2c, after dropping d's log.
    end=A-a-2*c
    assert z<=end and 2*end<A-b
    v=0
    for i in range(N):
        t=z*N+i*(end-z)
        n=(A-a-c)*N-t
        ln=lg(n,c*N)+800
        v+=A*(end-z)*N*ln//(t*((A-b)*N-t))+1
    return Q(v*A,DP*S)


def verify(a,b,z,c,D,target):
    assert D+b<A//2 and DP<A//2 and a+3*c>=A
    assert 0<=a<=b<z<c and (a>0 or b==0)
    vals=L(D,z),U(D,z,c),switched(a,b,z,c)
    value=vals[0]-vals[1]-vals[2]
    print('Parameters',a,b,z,c,D,'/',A)
    print('L U S floor times 10^6',*(int(t*10**6) for t in vals))
    print('L-U-S >=',value,'>',target)
    assert value>target


if __name__=='__main__':
    verify(0,0,3000,10000,14997,Q(342,1000))
    verify(0,0,3300,10000,14997,Q(259,1000))
    verify(0,0,3600,10000,14997,Q(144,1000))
    verify(0,0,3900,10000,14997,Q(19,1000))
    verify(1500,1503,2460,9500,13494,Q(17,1000))
