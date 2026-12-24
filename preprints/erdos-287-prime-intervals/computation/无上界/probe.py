"""One Lucas test for a known odd prime q. Standard library only.

The evidence that q itself is prime must be supplied separately.
The small exhaustive run obtains that evidence by an ordinary sieve.
"""
import argparse
from math import isqrt
from big_pair import primes, M, T, B


def odd_primes(stop):
    # Generate only as many small primes as the search needs.
    ps=[]
    for n in range(3,stop+1,2):
        prime=True
        for r in ps:
            if r*r>n:
                break
            if n%r==0:
                prime=False
                break
        if prime:
            ps.append(n)
            yield n


def first_probe(p):
    if p%8==5:
        return 1
    if p%8!=1:
        raise ValueError('p must be 1 mod 4')
    root=isqrt(p)
    if root*root==p:    # A square cannot produce a nonsquare at any modulus.
        return None
    for r in odd_primes(root):
        z=pow(p,(r-1)//2,r)
        if z==0:          # Proper factor, hence p is composite.
            return None
        if z==r-1:
            return r
    return None


def V_mod(q,j,p):
    # Binary powers in (Z/pZ)[T]/(T^2-2j).
    a,b=1,0
    d=2*j
    for bit in bin(q)[2:]:
        a,b=(a*a+d*b*b)%p,2*a*b%p
        if bit=='1':
            a,b=(a+d*b)%p,(a+b)%p
    return a*b%p


def mate_is_prime(q):
    """Assumes a prior proof of q's primality."""
    if q==2:
        return True
    if q<3 or q%2==0:
        raise ValueError('q must be a prime')
    p=2*q-1
    j=first_probe(p)
    return j is not None and V_mod(q,j,p)==0


def check(n):
    small=primes(2*n)
    table=set(small)
    assert list(odd_primes(n))==[r for r in small if 3<=r<=n]
    cases=hit=0
    for q in small:
        if q>n:
            break
        target=2*q-1 in table
        assert mate_is_prime(q)==target,q
        hit+=target
        cases+=1
    print('Independent sieve through q =',n,':',cases,'primes,',hit,'pairs.')
    q=((M*T)<<B)+1
    p=2*q-1
    assert first_probe(q)==first_probe(p)==1009
    assert V_mod(q,1009,p)==0
    print('The two 1037-digit primes have the same first probe, 1009.')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--max',type=int,default=1000000)
    args=ap.parse_args()
    check(args.max)
