"""Deterministic unit checks for the analytic argument. No analytic claims are inferred."""
from __future__ import annotations

import csv
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
TABLE = {5:(13,2671), 6:(101,1332329), 7:(73,79445), 8:(414,4005819),
         9:(186,325808), 10:(341,13613213), 11:(68,105712), 13:(609,1612172),
         14:(79,106878), 15:(767,1486748), 17:(106,9314), 18:(1020,8541224)}
PRIMES = [p for p in range(5,180) if all(p % i for i in range(2,isqrt(p)+1))]

def require(b, info):
    if not b:
        raise ArithmeticError(info)

def literal(n):
    # Subset sums of every divisor, using the definition of practical.
    sums=1
    for a in range(1,isqrt(n)+1):
        if n%a==0:
            sums |= sums<<a
            if a*a!=n:
                sums |= sums<<(n//a)
    return (sums+1)%(2**(n+1))==0

def test_table(N=6000):
    P=sum(1<<n for n in range(1,N+1) if literal(n))
    data={s:[] for s in TABLE}
    with (ROOT/'verification'/'exceptions.csv').open(encoding='ascii') as fp:
        for s,n in list(csv.reader(fp))[1:]:
            data[int(s)].append(int(n))
    for s,(length,last) in TABLE.items():
        require((len(data[s]),max(data[s]))==(length,last),s)
        require(data[s]==sorted(set(data[s])),s)
        covered=0
        t,f=0,0
        while f<=N:
            covered |= P<<f
            f+=1+(s-2)*t
            t+=1
        require([i for i in range(1,N+1) if not covered>>i&1]==
                [i for i in data[s] if i<=N],(s,N))
    return {'upper':N,'practical':P.bit_count(),'orders':len(data),'rows':sum(map(len,data.values()))}

def polynomial(s):
    return (2*(s-2),4-s) if s%2 else ((s-2)//2,1-(s-2)//2)

def crt(constraints):
    M=prod(q for z,q in constraints)
    return sum(z*(M//q)*pow(M//q,-1,q) for z,q in constraints)%M

def run_roots():
    rng=Random(373443)
    total=coords=0
    for s in range(5,265):
        if s%12 in (0,4):
            continue
        A,b=polynomial(s)
        F=lambda x: A*x*x+b*x
        for j in range(25):
            require(F(j)==(s-2)*((j*(1+s%2))*(j*(1+s%2)-1)//2)+j*(1+s%2),(s,j))
        B=2**7 if A%2==0 else 2*3**4
        inv={F(j)%B:j for j in range(B)}
        require(len(inv)==B,s)
        for _ in range(12):
            n=rng.randint(1,10**16)
            D=b*b+4*A*n
            L=[(p,z) for p in PRIMES if gcd(D*A,p)==1
               for z in [next((u for u in range(1,p) if (u*u-D)%p==0),0)] if z]
            if len(L)<8:
                continue
            rng.shuffle(L)
            t=rng.randint(1,3)
            def factor(a):
                (p,x),(q,y)=L[2*a:2*a+2]
                return p*q,crt([(x,p),(y,q)])
            zz=[factor(a) for a in range(t+1)]
            M=B*prod(u for u,z in zz)
            jB=inv[n%B]
            def root(signs):
                constraints=[(jB,B)]
                for (u,z),sig in zip(zz,signs):
                    constraints.append(((sig*z-b)*pow(2*A,-1,u),u))
                return crt(constraints)
            initial=root([-1]*(t+1))
            h=(2*A*jB+b)*pow(M//B,-1,A*B)%(A*B)
            require((h*(M//B)-b)%A==0,n)
            S=(h*(M//B)-b)//A
            for signs in product((-1,1),repeat=t):
                x=root(signs+(-1,))
                y=root(tuple(-a for a in signs)+(1,))
                delta=sum(z*pow(A*(M//u),-1,u)*(M//u)
                          for (u,z),sign in zip(zz,signs) if sign==1)
                require((x-initial-delta)%M==0 and (x+y-S)%M==0,(n,M,signs))
                require(F(x)%M==F(y)%M==n%M,(s,n,M))
                coords+=2
            total+=1
    return {'CRT_systems':total,'individual_roots':coords}

def test_poles():
    # In F_p the surviving coefficients are collected by actual collisions.
    n=0
    for p in (3,5,7,11,13):
        for k in range(2,min(p,6)):
            for shifts in product(range(1,p),repeat=k):
                w=[1]+[0]*(p-1)
                for t in shifts:
                    w=[(a-w[(i-t)%p])%p for i,a in enumerate(w)]
                require(any(w),(p,shifts))
                n+=1
    return n

def test_arcs():
    for k in range(1,13):
        pts=[sum((Fraction(1,2**(i+2)) for i,x in enumerate(combo) if x),Fraction(0))
             for combo in product(range(2),repeat=k)]
        u={(-x)%1 for x in pts}|{(Fraction(1,2)-x)%1 for x in pts}
        n=2**(k+1)
        require(u=={Fraction(i,n) for i in range(n)},k)
    return 12

if __name__=='__main__':
    print("TABLE",test_table())
    print("SIGNS",run_roots())
    print("POLES",test_poles())
    print("ARCS",test_arcs())
