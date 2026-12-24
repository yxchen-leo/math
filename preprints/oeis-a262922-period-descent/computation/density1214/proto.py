"""Exploration for variable R and the translated window -H..J about -R."""
from math import gcd,prod
from collections import defaultdict
from functools import lru_cache
@lru_cache(None)
def divisors(y):return [i for i in range(1,y+1,2) if y%i==0]
@lru_cache(None)
def primes(n):return [q for q in divisors(n) if q>1 and len(divisors(q))==2]
def run(r,U,a,H,J):
    def bounds(t,y):return -6*(max(-t,0)+7)<y<(0 if t<=0 else 6*t)
    def nexts(t,y,p,m):
        if p or (t-a)&1:
            if m==1:yield y+t,(p+t+1)&1
            else:yield y//m,p
        else:
            d=2
            while (t-a)%d==0 and y%d==0:
                yield y//(m*d),1
                if (t-a)%(2*d):yield y//(m*d),0
                d*=2
    @lru_cache(None)
    def live(t,y,p):
        if not bounds(t,y):return False
        if y==0 or t>=J:return True
        m=gcd(y,r-t,U)
        return any(live(t+1,z,b) for z,b in nexts(t,y,p,m))
    I={(y,p) for y in range(-6*(H+7)+1,0) for p in range(2)}
    if any(live(-H,y,p) for y,p in I):return -1,()
    forbid=defaultdict(set)
    @lru_cache(None)
    def power(q):
        d=q
        while U%d==0:d*=q
        return d
    for t in range(-H,J):
        if not I:break
        N=set()
        def blocked(l):
            return any(t%power(q) in forbid[q] for q in primes(l))
        for y,p in sorted(I):
            m=gcd(y,r-t,U)
            for l in divisors(abs(y)//m):
                if gcd(m*l,U)!=m or blocked(l):continue
                states=[(z,b) for z,b in nexts(t,y,p,m*l) if bounds(t+1,z)]
                if any(live(t+1,*s) for s in states):
                    q=max(primes(l))
                    forbid[q].add(t%power(q))
                    if len(forbid[q])==q:return 0,()
                else:N.update(states)
        I=N
    assert not I
    return prod(1-len(forbid[p])/p for p in forbid),[(p,len(forbid[p])) for p in forbid if forbid[p]]
if __name__=='__main__':
    import random
    random.seed(45)
    for U in [315,3465,45045,765765]:
        for p in range(2):
            found=[]
            for it in range(25):
                r=2*random.randrange(U)+p
                w=max(run(r,U,a,56,64) for a in range(1-p,20,2))
                found.append(max(0,w[0]))
            print(U,p,sum(found)/len(found),max(found),sum(z>0 for z in found),flush=True)

