"""Distinguishing the conjugate signs of 1 - 3 cos(2 pi u).

Companion to 全部代数关系.md. Python 3.10+, standard library.
All checks use integers or fractions. Run without -O.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import factorial, gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Python assertions are required")

def multiply(p,q):
    r=defaultdict(int)
    for (i,j),a in p.items():
        for (k,l),b in q.items():
            r[i+k,j+l]+=a*b
    return {k:v for k,v in r.items() if v}

def linear(c,u,v):
    return {(0,0):c, (1,0):u,(-1,0):u,(0,1):v,(0,-1):v}

def coefficients():
    # X = z+1/z, Y = w+1/w
    # (3X-2)(3Y-2)(X-Y)^2(2+X+Y)^2
    p=linear(1,0,0)
    for f in [linear(-2,3,0),linear(-2,0,3)]+[linear(0,1,-1)]*2+[linear(2,1,1)]*2:
        p=multiply(p,f)
    assert p[0,0]==-304
    del p[0,0]
    assert sum(abs(c) for c in p.values())==3264
    for (i,j),a in p.items():
        assert a==p[-i,j]==p[i,-j]==p[j,i]
        assert abs(i)+abs(j)<=6
    assert max(abs(a*d-b*c) for a,b in p for c,d in p)==26
    return p

@cache
def phi_mu(n):
    phi,mu=n,1
    d=2
    while d*d<=n:
        if n%d==0:
            phi=phi//d*(d-1)
            mu=-mu
            n//=d
            while n%d==0:
                mu=0
                n//=d
        d+=1
    if n>1:
        phi=phi//n*(n-1)
        mu=-mu
    return phi,mu

def ram(n):
    t,m=phi_mu(n)
    return Q(m,t)

def small_orders(cap):
    # n <= 2*phi(n)^2 follows prime power by prime power.
    return [n for n in range(1,2*cap*cap+1)
            if phi_mu(n)[0]<=cap and phi_mu(n)[1]]

def check_lines(p):
    # One representative per orbit of primitive directions.
    directions={(i//gcd(i,j),j//gcd(i,j)) for i,j in p if i>=j>=0}
    for a,b in sorted(directions):
        c={t:2*p.get((a*t,b*t),0) for t in range(1,7)}
        assert all(t<=6 for t in c) and c[1]!=0
        # For phi(d) >= 12 we use phi(d/gcd(d,t)) >= phi(d)/t.
        assert sum(abs(u)*t for t,u in c.items())<=12*(304-192)
        low=7 if not b else (2 if a==b else 1)
        for d in range(low,2*11**2+1):
            score=-304+sum(u*ram(d//gcd(d,t)) for t,u in c.items())
            if (a,b,d)==(1,1,6):
                assert score==-34
            else:
                assert score<=-192,(a,b,d,score)
        print('direction',a,b,'coefficients',tuple(u for u in c.values() if u))
    assert 3264//304==10 and 3264//192==17 and 3264//34==96

def candidates():
    bounds={delta*lcm(a,b) for delta in range(1,27)
            for a in small_orders(10) for b in small_orders(17)}
    bounds.update(delta*lcm(6,a) for delta in range(1,7) for a in small_orders(96))
    N=set()
    for n in bounds:
        for j in range(1,isqrt(n)+1):
            if n%j==0:
                N.update([j,n//j])
    print('denominator candidates including 1 through 6:',len(N),'max',max(N))
    return N

def atan_bounds(d):
    s=sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(20))
    return s, s+Q(1,41*d**41)

def cos_bounds(x):
    assert 0<x<2
    t=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(12))
    return t,t+x**24/factorial(24)

def thresholds(N):
    # Machin identity and alternating series with exact rational remainders
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    pi_l,pi_h=16*a-4*d,16*b-4*c
    L=Q(195913276015303,10**15)
    U=Q(195913276015304,10**15)
    assert 3<pi_l<pi_h<4 and 0<L<U<Q(1,4)
    assert 3*cos_bounds(2*pi_h*L)[0]>1
    assert 3*cos_bounds(2*pi_l*U)[1]<1
    assert all(int(L*n)==int(U*n) for n in N)
    return {n:int(L*n) for n in N}

def centered_units(m,n):
    return [a for a in range(1,m+1) if gcd(a,n)==1]

def check_signs(N):
    t=thresholds(N)
    signs={n:centered_units(t[n],n) for n in N if n>=7}
    exceptions=[]
    for n,S in sorted(signs.items()):
        # Test the stabilizer of the centered interval up to +/-1.
        # An h stabilizing the set must send 1 into the set.
        H=S[1:]
        for k in reversed(S):
            if not H: break
            H=[h for h in H if (k*h+t[n])%n<=2*t[n]]
        assert not H,('extra stabilizer',n,H)
        # In a putative cross-denominator match n and 2n (n odd),
        # first multiply the common input by a unit making a/n equal to 1/n.
        if not n%2 or 2*n not in signs or len(S)!=len(signs[2*n]): continue
        B=signs[2*n]
        for k in reversed(S):
            if not B: break
            j=k if k%2 else k+n
            B=[b for b in B if (j*b+t[2*n])%(2*n)<=2*t[2*n]]
        exceptions.extend((n,2*n,b) for b in B)
    print('nontrivial matches (n, 2n, b) with both sides taken up to sign:',exceptions)
    assert exceptions==[(7,14,1),(9,18,1)]

def cubic_norm(q,a):
    # Norm of a[0]+a[1]*w+a[2]*w^2 where w^3=q[0]+q[1]*w+q[2]*w^2.
    def shift(v):
        x,y,z=v
        return (q[0]*z,x+q[1]*z,y+q[2]*z)
    b=shift(a)
    c=shift(b)
    return sum(a[j]*(b[(j+1)%3]*c[(j+2)%3]-b[(j+2)%3]*c[(j+1)%3]) for j in range(3))

def exceptions():
    # w = 2 cos(pi/n), 2D_{1/(2n)}=2-3w, 2D_{1/n}=8-3w^2.
    for n,q,target in [(7,(-1,2,1),(-13,-43)),(9,(1,3,0),(-73,-19))]:
        norms=(cubic_norm(q,(2,-3,0)),cubic_norm(q,(8,0,-3)))
        assert norms==target
        assert all(gcd(n,p)==1 and all(p%d for d in range(2,isqrt(abs(p))+1)) for p in norms)
        print('cubic norms for',n,norms)

if __name__=='__main__':
    check_lines(coefficients())
    check_signs(candidates())
    exceptions()
    print('All exact tests passed.')
