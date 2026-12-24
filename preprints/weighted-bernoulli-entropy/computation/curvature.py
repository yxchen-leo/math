"""Exact lower bounds for -p(1-p) H'' of weighted Bernoulli sums.

No floating point is used for any bound. A bit of numerical conditioning
is gained by first canceling the derivatives for the underlying atoms.
See README.md for the polynomial identities and inequality directions.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import argparse
import time
from arrangement import spectrum, decode

S = 1 << 36
TERMS = 14
assert 3*S < 3**(2*TERMS+1)


def short_log(a,b):
    """Enclose S*log(a/b) for b <= a <= 2b."""
    assert b > 0 and b <= a <= 2*b
    if a == b:
        return 0,0
    v,w = a-b,a+b
    l = sum((2*S*v**j)//(j*w**j) for j in range(1,2*TERMS,2))
    return l,l+TERMS+1


LOG2 = short_log(2,1)


@lru_cache(maxsize=65536)
def ilog(a,b=1):
    if a < b:
        u,v = ilog(b,a)
        return -v,-u
    k = max(0,a.bit_length()-b.bit_length())
    if (b << k) > a:
        k -= 1
    u,v = short_log(a,b << k)
    return u+k*LOG2[0],v+k*LOG2[1]


def log_factor(lo,hi):
    """Integer lower bound for v*t when lo <= t <= hi."""
    return lambda v: v*(lo if v >= 0 else hi)


@lru_cache(maxsize=None)
def data(code,m):
    coeffs = [(k,c) for k,c in enumerate(decode(code,m)) if c]
    a = coeffs[0][0]
    assert a >= 1 and coeffs[-1][0] < m
    P, Q = [0]*(m+1), [0]*(m+1)
    R = []
    for k,c in coeffs:
        for j,t in enumerate([k*(k-1),-2*k*(m-k),(m-k)*(m-k-1)]):
            P[k-1+j] += c*t
            Q[k-1+j] += (k-a)*c*t
        for l,d in coeffs:
            if k<l:
                R.append((l-1,k-a,c*d*(l-k)**2))
    assert Q[0]==0
    return tuple((k-a,c) for k,c in coeffs), tuple(P), tuple(Q), tuple(R)


@lru_cache(maxsize=1024)
def monomials(m,L,U,D):
    """Rows of coefficients of (L+UX)^k (D+DX)^(m-k)."""
    return tuple(
        tuple(D**(m-k)*sum(comb(k,r)*comb(m-k,j-r)*L**(k-r)*U**r
                           for r in range(max(0,j-(m-k)),min(j,k)+1))
              for j in range(m+1))
        for k in range(m+1))


def transform(v,mat):
    return tuple(sum(t*u for t,u in zip(v,row)) for row in zip(*mat))


@lru_cache(maxsize=196608)
def contribution(code,m,L,U,D):
    assert 0<=L<U<=D
    f,P,Q,R = data(code,m)
    mat=monomials(m,L,U,D)

    # (1+z)^m times the loss in normalized curvature contributes
    # +P*log f - Q*log z minus a nonnegative rational variance term.
    # Replacing z^(k-a) by its right endpoint and f by its left endpoint
    # in that last term leaves a polynomial of degree at most m.
    def val(x):
        return sum(c*x**e*D**(m-e) for e,c in f)
    fl,fu=val(L),val(U)
    l0,l1=ilog(fl,D**m)[0],ilog(fu,D**m)[1]
    lp=log_factor(l0,l1)
    if L:
        lq=log_factor(-ilog(U,D)[1],-ilog(L,D)[0])
    else:
        # z log z decreases from 0 up to 1/4, as log 4 > 1.
        assert 4*U<=D and ilog(4)[0]>S
        Q=(*Q[1:],0)
        lq=log_factor(0,-((U*ilog(U,D)[0])//D))
    v=[0]*(m+1)
    for k,e,c in R:
        mult=(-S*c*U**e*D**(m-e))//fl
        v[k]+=mult
        v[k+1]+=2*mult
        v[k+2]+=mult
    return tuple(lp(a)+lq(b)+c for a,b,c in
                 zip(transform(P,mat),transform(Q,mat),transform(v,mat)))


@lru_cache(maxsize=1024)
def total(m,L,U,D):
    return tuple(S*comb(m,j)*(D+L)**(m-j)*(D+U)**j for j in range(m+1))


def cost(spec,m):
    return tuple((v,k) for v,k in Counter(spec).items() if v & (v-1) or (v.bit_length()-1) % (m+1))


def lower(C,m,L,U,D,num=1,den=1):
    # Prove strict positivity after multiplying by (D+DX)^m using
    # nonnegative polynomial coefficients on 0 <= X < infinity.
    v = [(m*den-num)*x for x in total(m,L,U,D)]
    for code,k in C:
        r=contribution(code,m,L,U,D)
        w=den*k
        for j in range(m+1):
            v[j]+=w*r[j]
    return min(v)>0


def check(C,m,num=1,den=1,counts=None,max_bits=18):
    stack = [(0,1,4),(1,2,4),(1,2,2)]
    while stack:
        L,U,D=stack.pop()
        if lower(C,m,L,U,D,num,den):
            if counts is not None:
                counts[D]+=1
        elif D>=1<<max_bits:
            return (L,U,D)
        else:
            stack.append((2*L,L+U,2*D))
            stack.append((L+U,2*U,2*D))
    return None


def run(path,m,num,den):
    start=time.monotonic()
    counts = Counter()
    n = 0
    assert 0 < num < m*den
    with path.open(encoding="ascii") as f:
        next(f)
        for line in f:
            w=tuple(map(int,line.split()))
            assert len(w)==m and all(a>0 for a in w)
            C=cost(spectrum(w),m)
            r=check(C,m,num,den,counts)
            if r is not None:
                raise AssertionError((w,r))
            n+=1
    print('proved lower bound',str(num)+'/'+str(den),'for m',m,'spectra',n,
          'accepted intervals',sorted(counts.items()),'seconds',round(time.monotonic()-start,2))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("m",type=int)
    cli.add_argument("path",type=Path)
    cli.add_argument("--num",type=int,default=1)
    cli.add_argument("--den",type=int,default=1)
    args=cli.parse_args()
    run(args.path,args.m,args.num,args.den)
