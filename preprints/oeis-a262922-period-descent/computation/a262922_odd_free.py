"""Admissible windows if every nontrivial divisor is a power of two.
The trial state consists of the residue mod U, and the parity.
An even division consumes at most v2(clock) digits. The next parity is
forced to be 1 except when all digits of the clock have been used.
"""
from math import gcd
from functools import lru_cache

def transitions(r,U,k,i,x,p):
    if gcd(gcd(i,U),x)>1:return
    if p or i%2:
        yield (x+i+r)%U,(p+i+r)%2,1
        return
    a=gcd(1<<k,i)
    if a<1<<k:
        b=1
        while b<a:
            b*=2;x=(x*(U+1)//2)%U
            yield x,1,b
        yield x,0,b
    else:
        # Conservative overestimate when the clock is zero mod 2^k.
        b=1;visited=set()
        while True:
            b*=2;x=(x*(U+1)//2)%U
            yield x,1,b
            if b>=a:
                if x in visited:break
                visited.add(x)
                yield x,0,b

def scan(r,U,k,limit,trace=False):
    # weight counts all non-alternating steps of the worst path
    s={(x,p):0 for x in range(U) for p in range(2)}
    for i in range(1,limit+1):
        w={}
        for (x,p),cost in s.items():
            for y,a,g in transitions(r,U,k,i,x,p):
                w[y,a]=max(w.get((y,a),0),cost+(g!=1+(i%2==0)))
        s=w
        if not s:return i,0,0
        if trace and (i<25 or i%40==0):print(i,len(s),max(s.values()))
    return i,len(s),max(s.values())
if __name__=='__main__':
    import sys
    U,k,N,r0,r1=map(int,sys.argv[1:6])
    sig=[]
    for r in range(r0,r1):
        v=scan(r,U,k,N)
        if v[1]:sig.append((r,*v))
        if r1-r0<=12:print(r,v,flush=True)
    print(len(sig),sig[:15])
