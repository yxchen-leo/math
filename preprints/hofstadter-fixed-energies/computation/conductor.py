"""Maximum n with a gap >= n/500 between adjacent reduced residue classes.
Method 1: totient sieve and runs. Method 2: independent factor counting
and direct inclusion-exclusion of bad residue classes by bit sets.
"""
from math import gcd,prod
import json
if not __debug__:raise RuntimeError("Enable assertions")

def bound():
    p=(2,3,5,7,11,13,17)
    assert prod(t-1 for t in p)>500*2**7
    assert prod(p[:-1])==30030 and prod(t-1 for t in p[:-1])==5760
    n=500*2**6*30030//5760
    assert n==166833
    return n

def runs(n):
    phi=list(range(n+1))
    rad=[1]*(n+1)
    count=[1]*(n+1)
    for p in range(2,n+1):
        if phi[p]!=p:continue
        for k in range(p,n+1,p):
            phi[k]-=phi[k]//p
            rad[k]*=p
            count[k]*=2
    bad=[]
    candidates=[]
    for q in range(501,n+1):
        if phi[q]>500*count[q]:continue
        candidates.append(q)
        r=rad[q]
        units=bytearray(b'1')*(r+1)
        d=r
        m=2
        while d>1:
            if d%m==0:
                units[::m]=b'0'*(r//m+1)
                d//=m
            m+=1
            if m*m>d:m=d
        # Search one full period, starting at 1 (which is a unit).
        # A gap of at least q/500 needs ceil(q/500)-1 nonunits.
        assert units.count(b'1')*q==phi[q]*r
        k=(q-1)//500
        if units.find(b'0'*k,1)>=0:bad.append(q)
    return candidates,bad

def check(n):
    # Independently generate exactly the q with phi(q) <= 500*2^omega(q).
    # Increasing primes and prime powers, using 2^omega/phi<=2 at all steps.
    primes=[]
    for t in range(2,n+1):
        for p in primes:
            if p*p>t:break
            if t%p==0:break
        if not primes or p*p>t:primes.append(t)
    candidates=set()
    bad=set()
    def visit(q,i,P,h):
        if q>500:
            assert q not in candidates
            candidates.add(q)
            # Periodic bits 1 in positions divisible by at least one p|q.
            v=0
            for p in P:v|=((1<<q)-1)//((1<<p)-1)
            k=(q-1)//500
            while k>1 and v:
                j=k//2
                v &= v>>j
                k-=j
            if v:bad.add(q)
        for j in range(i,len(primes)):
            p=primes[j]
            if q*p>n or h*(p-1)>500*2**(len(P)+1):break
            w=q*p
            z=h*(p-1)
            while w<=n and z<=500*2**(len(P)+1):
                visit(w,j+1,P+[p],z)
                z*=p
                w*=p
    visit(1,0,[],1)
    return sorted(candidates),sorted(bad)

def main():
    n=bound()
    cand,bad=runs(n)
    assert check(n)==(cand,bad)
    assert max(bad)==6930
    q=max(bad)
    vals=[k for k in range(1,q+2) if gcd(k,q)==1]
    length,a,b=max((b-a,a,b) for a,b in zip(vals,vals[1:]))
    assert length==14
    return dict(crude_limit=n,candidates_over_500=len(cand),
                survivors_over_500=len(bad),maximum=q,witness=[a,b],gap=length)
if __name__=='__main__':print(json.dumps(main(),indent=2))
