#!/usr/bin/env python3
"""Exact finite examples for the moving-threshold calculation, without ABC.

The sieve stops at 2^20. Here is why it gives the actual first 10,000
Ramanujan primes, even though they are defined using the entire tail.

For Y=2b >= 2^20 the central binomial coefficient is at least
2^Y/(Y+1). In its factorization every prime power contribution p^v
is at most Y by Legendre's formula. There are at most sqrt(Y) small
primes p <= sqrt(Y). The primes in (sqrt(Y),Y/3] contribute at most
4^(Y/3) by the elementary primorial bound. Those in (Y/3,Y/2] do
not occur. This gives

    2^(Y/3) <= (Y+1) * Y^(sqrt(Y)+D(Y)).

For 2^j <= Y < 2^(j+1), j >= 20, the possibility D(Y)<10,000 would
imply 2^j <= 3*(j+1)*(2^(floor(j/2)+1)+10,002), since Y+1 <= Y^2.
The reverse strict inequality is checked below for j=20,21. It then
holds by induction in steps of two, since the left side quadruples
and the right side grows by strictly less than that. Finally
D(2b+1) >= D(2b). Thus only the explicitly sieved values are needed.

The results give exact last failures in the region m<=n, and witness
lower bounds on the unrestricted least length. They do not give an
effective starting value of k for the unrestricted asymptotic theorem.
"""
from array import array
import argparse
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path

LIMIT=2**20
KMAX=10000
HERE=Path(__file__).resolve().parent

def ensure(ok,message):
    if not ok:
        raise ArithmeticError(message)

def sieve():
    for j in [20,21]:
        ensure(2**j>3*(j+1)*(2**(j//2+1)+KMAX+2),'tail inequality')
    flags=bytearray([1])*(LIMIT+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(LIMIT)+1):
        if flags[p]:
            flags[p*p::p]=bytes((LIMIT-p*p)//p+1)
    primes=[i for i,b in enumerate(flags) if b]
    pi=array('I',accumulate(flags))
    ensure(pi[LIMIT]==82025,'sieve boundary')
    r=[0]*(KMAX+1)
    k=KMAX
    for y in range(LIMIT-1,-1,-1):
        d=pi[y]-pi[y//2]
        while k>d:
            r[k]=y+1
            k-=1
        if k==0:
            break
    ensure(k==0 and r[1]==2 and r[2]==11,'small indices')
    for i in range(1,KMAX+1):
        y=r[i]
        ensure(r[i-1]<y and flags[y] and pi[y]-pi[y//2]==i,'Ramanujan prime')
        ensure(pi[y-1]-pi[(y-1)//2]==i-1,'predecessor')
    return primes,pi,r

def legendre_count(m,n,primes):
    # Directly compute v_p((m+n)!/m!) for the test v_p=1.
    # If the first increment is 1, the second must be zero. Higher
    # increments then vanish because their multiples are also p^2 multiples.
    y=m+n
    result=0
    for p in primes:
        if p>y:
            break
        if y//p-m//p==1 and y//(p*p)==m//(p*p):
            result+=1
    return result

def example(k,primes,pi,r):
    y=r[k]
    a0=(y-1)//3
    b=7*y//20
    start=pi[a0]
    window=primes[start:pi[b]]
    ensure(bool(window),'empty prime interval')
    def index(a):
        return max(i for i in range(1,k+1)
            if i+max(0,pi[a]-pi[(r[i]-1)//3])<=k)
    def d(u):
        return pi[u]-pi[u//2]
    def g(a,u):
        return d(u)+max(0,pi[a]-pi[u//3])
    def check(a,j,full):
        t=r[j]
        n=t-a-1
        ensure(a<=n and t>=7,'outside the counted triangle')
        ensure(g(a,t-1)==legendre_count(a,n,primes)==k-1,'factorial valuations')
        ensure(g(a,t)>=k,'transition')
        if full:
            # Beyond R_k the definition gives D>=k, so this is exhaustive.
            ensure(all(g(a,u)>=k for u in range(t,y+1)),'later failure')
        return dict(a=a,index=j,T=t,last_failing_length=n,
                    exact_count_at_failure=k-1,lower_bound_on_full_threshold=n+1)
    j=k
    changes=[]
    for p in window:
        last=r[j]
        while j and j+max(0,pi[p]-pi[(r[j]-1)//3])>k:
            j-=1
        ensure(j>0,'edge missing')
        check(p,j,False)
        changes.append((p,last-r[j]))
    ensure(sum(z for _,z in changes)==y-r[j],'sum of changes')
    pmax,drop=max(changes,key=lambda pair:pair[1])
    offsets=sorted({0,1,a0,window[0]-1,window[0],pmax-1,pmax,b})
    checks=[check(a,index(a),True) for a in offsets]
    result=dict(k=k,R=y,first_prime=window[0],last_offset=b,
                primes_in_range=len(window),sum_of_extra_decreases=y-r[j],
                largest_extra_decrease=drop,first_maximizer=pmax,witnesses=checks)
    if k==10000:
        result["prime_steps"]=[list(z) for z in changes]
    return result

def small_failure(primes,pi,r):
    # At this size the asymptotic law does not hold yet.
    k=100
    a=503
    j=max(i for i in range(1,k+1) if i+max(0,pi[a]-pi[(r[i]-1)//3])<=k)
    y=r[j]
    ensure((r[k],j,y)==(1439,69,941) and 20*a<=7*r[k],'small index data')
    g=lambda u: pi[u]-pi[u//2]+max(0,pi[a]-pi[u//3])
    ensure(g(y-1)==k-1 and all(g(u)>=k for u in range(y,r[k]+1)),'endpoint model')
    n=y-a
    first=legendre_count(a,n,primes)
    later=legendre_count(a,493,primes)
    ensure((first,later)==(93,99),'extrapolation check')
    return dict(k=k,R=r[k],a=a,index=j,T=y,predicted_length=n,actual_count=first,
                longer_length=493,count_on_longer_block=later,
                full_threshold_at_least=494)

def make():
    primes,pi,r=sieve()
    cases=[example(k,primes,pi,r) for k in (200,300,500,1000,5000,10000)]
    return dict(sieve_limit=LIMIT,tail_bound=KMAX,scope='Exact for m <= n in the examples. Lower bounds for all starting offsets.',
                small_failure=small_failure(primes,pi,r),examples=cases)

def main():
    ap=argparse.ArgumentParser(description='Recheck finite examples with a sieve and factorial valuations')
    ap.add_argument('--write',action='store_true',help='regenerate the data file')
    a=ap.parse_args()
    target=HERE/'threshold_examples.json'
    data=make()
    if a.write:
        target.write_bytes((json.dumps(data,indent=2)+'\n').encode())
    ensure(data==json.loads(target.read_bytes()),'stored examples differ')
    print(data['scope'])
    print('Extrapolation fails',data['small_failure'])
    for row in data['examples']:
        print({k:v for k,v in row.items() if k not in ('witnesses','prime_steps')})
    print('All the finite examples agree.')

if __name__=='__main__':
    main()
