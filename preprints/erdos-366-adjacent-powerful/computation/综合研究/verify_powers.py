"""Integer-only verification. No external packages, primality oracle or factor table."""
from math import gcd, isqrt
import argparse, hashlib, json
from pathlib import Path

def check_pratt(cert):
    primes={2}
    for n,g,parts in cert:
        assert n>=3 and 1<g<n and pow(g,n-1,n)==1
        u=n-1
        for p in parts:
            assert p in primes and u%p==0
            assert gcd(pow(g,(n-1)//p,n)-1,n)==1
            while not u%p:u//=p
        assert u==1
        primes.add(n)
    return primes

def ec_add(a,n,P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P
    u,v=Q
    if x==u:
        if (y+v)%n==0:return None
        assert y==v
        t=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        t=(v-y)*pow(u-x,-1,n)%n
    z=(t*t-x-u)%n
    return z,(t*(x-z)-y)%n

def ec_mul(a,n,P,k):
    assert k>0
    Q=None
    for b in bin(k)[2:]:
        Q=ec_add(a,n,Q,Q)
        if b=='1':Q=ec_add(a,n,Q,P)
    return Q

def check_ecpp(cert,primes):
    steps=0
    for chain in cert:
        assert chain
        for n,t,s,a,(x,y) in reversed(chain):
            m=n+1-t
            assert n>3 and s>=1 and m>0 and m%s==0
            q=m//s
            assert q in primes and q<n and q>(isqrt(isqrt(n))+2)**2
            # Every reduction at a prime divisor is a smooth elliptic curve.
            b=(y*y-x**3-a*x)%n
            assert gcd(n,6*(4*a**3+27*b*b))==1
            Q=ec_mul(a,n,(x%n,y%n),s)
            assert Q is not None and ec_mul(a,n,Q,q) is None
            primes.add(n)
            steps+=1
    return steps

def trial_prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def check_tables(source):
    raw=source.read_bytes()
    c=json.loads(raw)
    primes=check_pratt(c['pratt'])
    steps=check_ecpp(c['ecpp'],primes)
    bounds={2:1500,3:900,5:600,6:550,7:500,10:450,11:400,12:400}
    expected={(x,p) for x,b in bounds.items() for p in range(3,b,2) if trial_prime(p)}
    ntest=len(expected)
    for x,p,q in c['tests']:
        expected.remove((x,p))
        assert q>p and q in primes
        d=p
        if pow(x,d,q)!=1:
            # 2 exactly divides x-1, so x^k-1 powerful forces 2|k.
            assert x%4==3
            d=2*p
        assert pow(x,d,q)==1 and pow(x,d,q*q)!=1
    assert not expected
    for x,q in zip(bounds,[3,5,3,5,3,11,3,5],strict=True):
        assert q>2 and trial_prime(q)
        assert pow(x,4,q)==1 and pow(x,4,q*q)!=1
    return dict(verified=ntest+len(bounds),pratt_steps=len(c['pratt']),elliptic_steps=steps,
                prime_proofs=len(primes),bound=bounds,
                certificate_sha256=hashlib.sha256(raw).hexdigest())

if __name__=='__main__':
    if not __debug__:raise SystemExit('do not disable assertions')
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    print(json.dumps(check_tables(p.parse_args().source),indent=2))
