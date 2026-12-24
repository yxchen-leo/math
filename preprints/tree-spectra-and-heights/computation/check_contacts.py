"""Integer checks for specialization, root collisions, moving supports and S-parts."""
from fractions import Fraction as Q
from math import gcd, isqrt
from binary_tree import invariant

if not __debug__:
    raise RuntimeError("Run without -O")

CUTS=[[0],[1],[2],[3],[0,1]]


def value(d,v):
    z=invariant(dict(dims=[d,2,2,2],cuts=CUTS,values=v))
    f=z["forest"]
    B=Q(f["arch_numerator"],f["arch_denominator"])
    return z,f["component_lcm"],B


def paired(A,B):
    u=[1,0,0,1]
    v=[0,A,B,0]
    return [a*f-b*e for a,b in zip(u,v) for e,f in zip(u,v)]


def root_tests():
    count=0
    for a in range(-8,10):
        for b in range(1,8):
            if a*(a-3*b)==0 or gcd(a,b)>1:
                continue
            z,q,H=value(2,paired(a,a-3*b))
            M=16*(a*(a-3*b))**2
            assert z["delta"]==M and M%(q*q)==0 and M<=H
            if (a,b)==(6,1):
                assert q==9 and M==5184 and H==Q(670761,100)
                assert all(r["d"]==9 for r in z["checks"])
                assert (M//16)==2**2*3**4
            count+=1
    print("PASS",count,"primitive paired specializations, including two roots congruent at p=3")
    count=0
    for a in range(1,14):
        for b in range(1,8):
            if a==b or gcd(a,b)>1:
                continue
            # (X,5Y,0) times 000 plus (0,0,X-Y) times 111.
            t=[0]*24
            t[0],t[8],t[-1]=a,5*b,a-b
            z,q,H=value(3,t)
            s=gcd(a,5*b)
            assert z["delta"]==s*s*(a-b)**2 and q==abs(a-b)*s
            assert z["support_sq"]==[(a*a+25*b*b)//(s*s),1,1,1]
            assert H==(a-b)**2*(a*a+25*b*b)
            count+=1
    print("PASS",count,"moving support cases with saturation gcd(a,5b)")


def quadratics():
    # a+b sqrt(2) of norm 7^n. Multiplication by 3-2 sqrt(2)
    # renormalizes the archimedean size; the inverse unit restores b ~ a.
    a,b=1,0
    for n in range(1,121):
        a,b=3*a+2*b,a+3*b
        while 2*a<3*b:
            a,b=3*a-4*b,3*b-2*a
            assert a>0 and b>0
        assert a*a-2*b*b==7**n and 7**n<=a*a<=9*7**n
        assert gcd(a,b)==1 and b%7!=0
        c,d=3*a+4*b,2*a+3*b
        assert c*c-2*d*d==7**n and c*c<=17**2*7**n and 2*c<=3*d
        assert d%7!=0
    print("PASS 120 primitive norm-7^n constructions, exact height bounds for a 7-adic irrational target")
    for n in range(1,121):
        b=3**n
        a=isqrt(2*b*b)
        if a%3==0:
            a+=1
        w=abs(a*a-2*b*b)
        assert 0<w<4*b and gcd(a,b)==1 and w%3!=0
        D=w**2*b**4
        assert D<16*b**6 and D//3**(4*n)%3!=0
    print("PASS 120 samples of the real/p=3 split for (X^2-2Y^2)^2 Y^4")
    # Two primes. Solve c ≡ b*sqrt(2) mod 7^m, b=3^n.
    r,m,M=3,1,7
    for n in range(2,122):
        b=3**n
        while M*7<=b:
            r,=[r+t*M for t in range(7) if ((r+t*M)**2-2)%(7*M)==0]
            m+=1
            M*=7
        a=(r*b)%M
        if a%3==0:
            a+=M
        assert gcd(a,b)==1 and (a*a-2*b*b)%M==0
        assert 0<a<=2*b and M<=b<7*M
        D=(a*a-2*b*b)**2*b**4
        assert 0<D<=4*b**8 and D%(M*M*b**4)==0
        if n<7:
            z,q,H=value(2,paired(a*a-2*b*b,b*b))
            assert z["delta"]==16*D and 16*D<=H
    print("PASS 120 simultaneous p=3 and p=7 constructions, lower exponent 3/4")


if __name__=="__main__":
    root_tests()
    quadratics()
