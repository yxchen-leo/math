"""Exact class number of Q(sqrt(-d)) for squarefree d = 1 or 2 mod 4.
Uses reduced positive forms of discriminant -4*d. Python standard library only.
No tables, primality heuristics, floating-point arithmetic, or factoring oracle.
"""
from array import array
from math import isqrt
from functools import lru_cache


def spf(n):
    """Smallest prime factors up to n, with primes marked by zero."""
    f=array('I',[0])*(n+1)
    for p in range(2,isqrt(n)+1):
        if not f[p]:
            for j in range(p*p,n+1,p):
                if not f[j]:f[j]=p
    return f


def prime_root(t,p):
    """Return a square root modulo an odd prime (Tonelli-Shanks)."""
    t%=p
    assert t and p%2 and pow(t,(p-1)//2,p)==1
    u=p-1
    s=0
    while u%2==0:
        u//=2
        s+=1
    v=2
    while pow(v,(p-1)//2,p)==1:v+=1
    b=pow(v,u,p)
    z=pow(t,u,p)
    y=pow(t,(u+1)//2,p)
    while z!=1:
        i=1
        g=z*z%p
        while g!=1:
            g=g*g%p
            i+=1
        assert 0<i<s
        h=pow(b,1<<(s-i-1),p)
        y=y*h%p
        b=h*h%p
        z=z*b%p
        s=i
    assert y*y%p==t
    return y


def class_number(d,check=False):
    """Return h, contribution from a^2<d and from a^2>d, with root counts."""
    assert d>1 and d%4 in (1,2)
    N=isqrt(4*d//3)
    I=isqrt(d)
    assert I*I<d
    f=spf(N)
    rho=array('I',[0])*(N+1)
    rho[1]=1
    for a in range(2,N+1):
        if f[a]:
            p=f[a];b=a//p
            if b%p:
                rho[a]=rho[b]*rho[p]
            elif rho[p]==2:
                rho[a]=rho[b]
        else:
            assert d%(a*a) # checks squarefreeness
            if a==2 or d%a==0:rho[a]=1
            elif pow(-d,(a-1)//2,a)==1:rho[a]=2

    @lru_cache(maxsize=16384)
    def roots(p,m):
        """Roots modulo m=p^k when rho[m]>0."""
        if rho[p]==1:
            assert m==p
            return ((-d)%p,)
        assert rho[p]==2 and rho[m]==2
        y=prime_root(-d,p)
        q=p
        while q<m:
            q*=p
            y=(y-(y*y+d)*pow(2*y,-1,q))%q
        assert y*y%m==(-d)%m and y!=m-y
        return (y,m-y)

    def all_roots(a):
        r=[0]
        s=1
        v=a
        while v>1:
            p=f[v] or v
            m=p
            v//=p
            while not v%p:
                m*=p;v//=p
            u=pow(s,-1,m)
            r=[x+s*((y-x)*u%m) for x in r for y in roots(p,m)]
            s*=m
        assert s==a and len(r)==len(set(r))==rho[a]
        return r

    inner=sum(rho[1:I+1])
    outer=0
    for a in range(I+1,N+1):
        if not rho[a]:continue
        for x in all_roots(a):
            b=x if 2*x<=a else x-a
            c,t=divmod(d+b*b,a)
            assert not t and -a<2*b<=a
            if c>a or (c==a and b>=0):
                outer+=1
    if check:
        assert N<2000
        total=0
        for a in range(1,N+1):
            brute=[j for j in range(a) if (j*j+d)%a==0]
            assert len(brute)==rho[a]
            if brute:
                assert sorted(all_roots(a))==brute
            for b in range(-((a-1)//2),a//2+1):
                if (b*b+d)%a==0:
                    c=(b*b+d)//a
                    if c>a or (c==a and b>=0):
                        total+=1
        assert inner+outer==total
    return dict(d=d,h=inner+outer,inner=inner,outer=outer,limit=N,root_sum=sum(rho))


def tests():
    for d in range(2,700):
        if d%4 in (1,2) and all(d%(p*p) for p in range(2,isqrt(d)+1)):
            class_number(d,True)
    for d,h in ((2,1),(5,2),(6,2),(10,2),(14,4),(17,4),(41,8)):
        assert class_number(d)['h']==h


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    import argparse, json
    ap=argparse.ArgumentParser()
    ap.add_argument('d',type=int,nargs='*')
    args=ap.parse_args()
    tests()
    for d in args.d:
        print(json.dumps(class_number(d)),flush=True)
