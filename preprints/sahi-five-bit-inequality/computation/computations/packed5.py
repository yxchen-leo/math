"""Exact independent coefficient check by Kronecker substitution, without finite fields."""
from math import prod, comb, factorial
from time import monotonic
from sys import argv
from flint import fmpz as Z
from fairgen import families, degs

def one(g):
    n=len(g);d=degs(g)
    # Uniform bound for every integer coefficient, including signed sums.
    B=factorial(n)*prod(comb(t,t//2)for t in d)
    width=B.bit_length()+1
    L=prod(t+1 for t in d)
    step=[prod(t+1 for t in d[:i])for i in range(5)]
    Y=[Z(1)<<(width*t)for t in step]
    # The law of X is weighted by the monomial y^X. On each cycle
    # insert dummy independent copies to reach the full multidegree.
    depends=[sum(1<<j for j in range(n) if any(u>>i&1 for u in g[j]))for i in range(5)]
    all_sets=(1<<n)-1
    M=[Z(0)]*(1<<n)
    for x in range(32):
        sat=sum(1<<j for j in range(n) if all((x&u)!=u for u in g[j]))
        M[sat]+=Z(1)<<(width*sum(step[i]for i in range(5)if x>>i&1))
    for j in range(n):
        bit=1<<j
        for v in range(1<<n):
            if not(v&bit):M[v]+=M[v+bit]
    powers=[[(1+Y[i])**q for q in range(d[i]+1)]for i in range(5)]
    for v in range(1,1<<n):
        c=factorial(v.bit_count()-1)
        m=M[v]*c
        for j,t in enumerate(depends):
            q=(v&t).bit_count()
            if q==0:
                m,rem=divmod(m,1+Y[j])
                if rem:raise ValueError(v)
            if q>1:m*=powers[j][q-1]
        M[v]=m
    # The same first-cycle identity, here using the least label.
    E=[Z(0)]*(1<<n)
    E[0]=Z(-1)
    for v in [*range(2,1<<n,2),all_sets]:
        mask=v^(v&-v)
        sub=mask
        a=M[v]
        while sub:
            a-=M[v^sub]*E[sub]
            sub=(sub-1)&mask
        E[v]=a
    poly=E[all_sets]
    unit=((Z(1)<<(width*L))-1)//((Z(1)<<width)-1)
    marker=unit<<(width-1)
    if ((poly+marker)&marker)!=marker:raise ValueError(('negative',g))
    # Read coefficients through the marker bit in marker-poly: only zeros contribute.
    # The negative test above avoids borrow into the neighboring digit.
    zeros=int((marker-poly)&marker).bit_count()
    return L,zeros

def main():
    start=monotonic()
    nwant=set(map(int,argv[1:])) if argv[1:]else set(range(3,11))
    gs=sorted((len(g),g)for g,_ in families()if len(g)in nwant)
    for n in sorted(nwant):
        a=b=j=0
        for k,g in gs:
            if k!=n:continue
            x,y=one(g)
            a+=x;b+=y;j+=1
            if j%2000==0:print("progress",n,j,round(monotonic()-start,1),flush=True)
        print("verified",n,j,a,b,round(monotonic()-start,2),flush=True)
if __name__=='__main__':main()
