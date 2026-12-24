"""Strict concavity of H_w minus the ordinary binomial entropy.

After dividing out z the two sides can be compared all the way to zero.
Everything below uses integers, including the logarithm enclosures.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import argparse
import time
from arrangement import spectrum
from curvature import S, ilog, log_factor, monomials, transform, data, cost


@lru_cache(maxsize=196608)
def term(code,m,L,U,D,sgn=1):
    assert 0<=L<U<=D and sgn in (-1,1)
    f,P,Q,R=data(code,m)
    assert P[0]==Q[0]==0
    mat=monomials(m-1,L,U,D)
    def val(x):
        return sum(c*x**e*D**(m-e) for e,c in f)
    fl,fu=val(L),val(U)
    if sgn<0:
        # The comparison distribution has only pure powers at each sum.
        assert len(f)==1 and not R and not any(Q)
    l0,l1=ilog(fl,D**m)[0],ilog(fu,D**m)[1]
    lp=log_factor(l0,l1) if sgn>0 else log_factor(-l1,-l0)
    T=Q[1:]
    correction=0
    if L:
        lq=log_factor(-ilog(U,D)[1],-ilog(L,D)[0])
    else:
        assert 4*U<=D and ilog(4)[0]>S and T[0]>=0
        # Take the logarithmic singularity out before estimating the tail.
        correction=-T[0]*ilog(U,D)[1]
        T=(*T[1:],0)
        lq=log_factor(0,-(U*ilog(U,D)[0]//D))
    v=[0]*m
    v[0]=correction
    for k,e,c in R:
        mult=(-S*c*U**e*D**(m-e))//fl
        assert k>=1
        v[k-1]+=mult
        v[k]+=2*mult
        v[k+1]+=mult
    return tuple(lp(a)+lq(b)+c for a,b,c in
                 zip(transform(P[1:],mat),transform(T,mat),transform(v,mat)))


@lru_cache(maxsize=1024)
def baseline(m,L,U,D):
    return tuple(map(sum,zip(*[term(comb(m,k) << (k*(m+1)),m,L,U,D,-1)
                               for k in range(1,m)])))


def check_excess(C,m,counts=None,max_bits=18):
    stack=[(0,1,4),(1,2,4),(1,2,2)]
    while stack:
        L,U,D=stack.pop()
        v=list(baseline(m,L,U,D))
        for code,k in C:
            r=term(code,m,L,U,D)
            for j in range(m):
                v[j]+=k*r[j]
        if min(v)>0:
            if counts is not None:
                counts[D]+=1
        elif D>=1<<max_bits:
            return (L,U,D)
        else:
            stack.append((2*L,L+U,2*D))
            stack.append((L+U,2*U,2*D))
    return None


def run(path,m):
    start=time.monotonic()
    counts=Counter()
    n=0
    with path.open(encoding="ascii") as f:
        next(f)
        for line in f:
            w=tuple(map(int,line.split()))
            assert len(w)==m and min(w)>0
            if min(w)==max(w):
                continue
            C=cost(spectrum(w),m)
            r=check_excess(C,m,counts)
            if r is not None:
                raise AssertionError((w,r))
            n+=1
    print('strict excess concavity','m',m,'spectra',n,
          'accepted intervals',sorted(counts.items()),'seconds',round(time.monotonic()-start,2))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("m",type=int)
    cli.add_argument("path",type=Path)
    args=cli.parse_args()
    run(args.path,args.m)
