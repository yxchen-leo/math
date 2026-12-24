"""Explore the odd denominator portion of a shifted window.
K is a large multiple of the odd part of T, K=b mod arbitrarily high powers of 2.
States are (integer projected input, parity of slope) with None meaning either.
"""
from math import gcd
def v2(n):return (abs(n)&-abs(n)).bit_length()-1 if n else 10**6
def step(R,b,i,x,c):
    n=v2(b+i)
    g=gcd(i,x)
    if g:g>>=v2(g)
    if n==0 or c!=x%2:
        u=c if n==0 else 1-x%2
        if g==1:yield (x+i+R,None if u is None else 1-u)
        else:yield (x//g,u)
    if c!=1:
        for h in range(1,min(v2(x),n)+1):
            y=x//(g<<h)
            yield (y,None if h==n else 1-y%2)
def run(R,b,S,L,trace=False):
    high=0
    for i in range(1,L+1):
        S={w for x,c in S for w in step(R,b,i,x,c)}
        if not S:return i,high,S
        high=max(high,len(S))
        if trace and (i<32 or i%100==0):print(i,len(S),list(S)[:5])
    return L+1,high,S
if __name__=='__main__':
    from sys import argv
    low,high,L,J=map(int,argv[1:5])
    for R in range(low,high+1):
        S={(1,None)}
        out=[]
        for b in range(1,J,2):
            d,_,z=run(R,b,S,L)
            out.append((d,b,len(z)))
        print(R,min(out),max(out),sum(d>L for d,b,n in out),flush=True)
