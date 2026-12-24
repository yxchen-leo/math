"""Independent finite certificates for 8 n + 1 = r t^2 with r in {1,17,713}."""
from __future__ import annotations
from math import isqrt
from hashlib import sha256

W = 8192
# For each r, check a list of actual practical moduli, without assuming
# a precomputed list of split primes or of moduli available for dilation.
MODULI = {
    1: (12000,13200),
    17: (8632,9256,9776,10336,11024,12272,13312,14144,15808),
    713: (8704,9328,10384,11264,12496,13904,15664,16544),
}
EXPECTED = {1:[15], 17:[1124,3572,4694,11324], 713:[10784]}

def check(test,*info):
    if not test:
        raise ArithmeticError(info)

def divisors(v):
    L,R=[],[]
    for d in range(1,isqrt(v)+1):
        if v%d==0:
            L.append(d)
            if d*d<v:
                R.append(v//d)
    return L+R[::-1]

def sigma(v):
    total=0
    for e in divisors(v):
        check(e<=total+1,"not practical",v,e,total)
        total+=e
    return total

def band(r,M):
    odd=M//(M&-M)
    # Check the square condition on the whole odd part, including
    # ramified primes. One prime power will give a pair of distinct roots.
    z=next(i for i in range(odd) if (i*i-r)%odd==0)
    targets=[]
    for p in divisors(odd)[1:]:
        if len(divisors(p))!=2:
            continue
        check(p*p<=W,M,p)
        if z%p:
            a=p
            while odd%(a*p)==0:
                a*=p
            targets.append(a)
    q=min(targets)
    G=M-M//q
    return 2*G*G,M*sigma(M),q,z

def positive(v):
    """A sufficient-only shortcut, returning the practical prefix as witness."""
    if v==1:
        return 1
    x=v
    a=1
    S=1
    j=2
    while x>S+1:
        if j>S+1 or j*j>x:
            return 0
        if x%j==0:
            t=1
            while x%j==0:
                x//=j
                a*=j
                t=t*j+1
            S*=t
        j=3 if j==2 else j+2
    return a

def missing(v):
    total=0
    for e in divisors(v):
        if e>total+1:
            check(total+1<v and sum(d for d in divisors(v) if d<=total+1)==total,v)
            return total+1
        total+=e
    raise ArithmeticError(("missed practical remainder",v))

def finite(r):
    fails=[]
    total=neg=0
    records=sha256()
    for t in range(1,isqrt(16*W**2//r)+1,2):
        n=(r*t*t-1)//8
        if n==0:
            continue
        check(8*n+1==r*t*t and n<2*W*W,n,t,r)
        total+=1
        k=0
        while k*(2*k-1)<n:
            v=n-k*(2*k-1)
            a=positive(v)
            if a:
                check(v%a==0 and v//a<=sigma(a)+1,n,k,a)
                records.update(f"{r},{t},{n},{k},{a}\n".encode("ascii"))
                break
            k+=1
        else:
            fails.append(n)
            for j in range(k):
                y=missing(n-j*(2*j-1))
                records.update(f"{r},{t},{n},{j},-{y}\n".encode("ascii"))
                neg+=1
    check(fails==EXPECTED[r],r,fails)
    print(f"r={r} prefix={total} unrepresented={fails} rejected_indices={neg} sha256={records.hexdigest()}")

def main():
    for r,seq in MODULI.items():
        h=2*W*W
        for M in seq:
            low,up,q,z=band(r,M)
            check(low<=h<up,r,M,h,low,up)
            h=up
            print(f"r={r} M={M} flip={q} root={z} start={low} end={up}")
        check(h>=8*W*W,r,h)
        finite(r)

if __name__=="__main__":
    main()
