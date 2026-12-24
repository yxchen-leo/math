"""Independent rational audit in the original probability variable p.

For each output mass P=p^a F, use
    P'^2 / P = a^2 p^(a-2) F + 2a p^(a-1) F' + p^a F'^2/F.
The last term has the global lower bound p^a(2t F'-t^2 F)
for any rational t. The comparison distribution has Fisher m/(pq).
This route uses neither pairwise conditional variances nor odds ratios.
"""
import argparse
from math import comb
from functools import lru_cache
from collections import Counter
from time import monotonic

SCALE=1<<30


def unit_log(a,b):
    # log(a/b) = sum ((a-b)/a)^k / k, ratio at most 1/2.
    # The discarded tail is at most 2^-32.
    assert 0<b<=a<=2*b
    t=sum((SCALE*(a-b)**k)//(k*a**k) for k in range(1,33))
    return (t,t+33)


LOGTWO=unit_log(2,1)


@lru_cache(maxsize=16384)
def log_bounds(a,b=1):
    assert a>0 and b>0
    if a==b:
        return (0,0)
    if a<b:
        low,high=log_bounds(b,a)
        return -high,-low
    power=0
    while a>2*b:
        power+=1
        b*=2
    low,high=unit_log(a,b)
    return low+power*LOGTWO[0],high+power*LOGTWO[1]


def cells(w):
    # Direct subset enumeration, no encoding of the size polynomial.
    by_sum={}
    for mask in range(1<<len(w)):
        active=[v for i,v in enumerate(w) if (mask>>i)&1]
        h=by_sum.setdefault(sum(active), [0]*(1+len(w)))
        h[len(active)]+=1
    return Counter(map(tuple,by_sum.values()))


def shift(v,r):
    if r<0:
        assert not any(v[:-r])
        return v[-r:]
    return (0,)*r+tuple(v)


def derivative(v):
    return tuple(i*a for i,a in enumerate(v) if i)


def times_q(v):
    return tuple(a-b for a,b in zip((*v,0),(0,*v)))


def cell_poly(c):
    m=len(c)-1
    out=[0]*(m+1)
    for k,count in enumerate(c):
        for j in range(m-k+1):
            out[j+k]+=(-1)**j*comb(m-k,j)*count
    return tuple(out)


@lru_cache(maxsize=4096)
def matrix(k,L,U,D):
    return tuple(tuple(sum(comb(i,t)*comb(k-i,j-t)*D**(k-i)*L**(i-t)*U**t
                           for t in range(max(0,j+i-k),min(i,j)+1)) for i in range(k+1))
                 for j in range(k+1))


def project(poly,degree,L,U,D):
    # p=(L+U x)/(D+D x).
    assert len(poly)<=degree+1
    return tuple(sum(a*b for a,b in zip(row,poly))
                 for row in matrix(degree,L,U,D))


def minimum_product(t,lo,hi):
    return t*(lo if t>=0 else hi)


@lru_cache(maxsize=80000)
def pieces(c,L,U,D):
    m=len(c)-1
    n=m+1
    a=next(i for i,t in enumerate(c) if t)
    P=cell_poly(c)
    F=shift(P,-a)
    E=derivative(F)
    Q=times_q(derivative(derivative(P)))
    fs=project(F,m-a,L,U,D)
    bounds=[log_bounds(v,D**(m-a)*comb(m-a,j)) for j,v in enumerate(fs)]
    lo=min(x[0] for x in bounds)
    hi=max(x[1] for x in bounds)
    cell_log=tuple(minimum_product(v,lo,hi) for v in project(Q,n,L,U,D))

    # R is initially p*q times the first two terms of P'^2/P.
    R=[0]*(m+1)
    if a:
        for j,v in enumerate(times_q(shift(F,a-1))):
            R[j]+=a*a*v
        for j,v in enumerate(times_q(shift(E,a))):
            R[j]+=2*a*v
    # In the sum of these R, the constant is m, which cancels the
    # reference Fisher term. Check this cancellation in the caller.
    poly=project(R[1:],n,L,U,D)
    qF=times_q(shift(F,a))
    qE=times_q(shift(E,a))
    # t=F'(mid)/F(mid), written over a common positive denominator.
    val=lambda v:sum(y*(L+U)**i*(2*D)**(m-i) for i,y in enumerate(v))
    s,t=val(E),val(F)
    assert t>0
    dual=tuple((SCALE*(2*s*t*x-s*s*y))//(t*t)
               for x,y in zip(project(qE,n,L,U,D),project(qF,n,L,U,D)))
    v=tuple(x+y*SCALE+z for x,y,z in zip(cell_log,poly,dual))
    return v,tuple(a*x for x in Q),R[0]


@lru_cache(maxsize=4096)
def reference(m,L,U,D):
    v=[0]*(m+2)
    for k in range(m+1):
        b=comb(m,k)
        lo,hi=log_bounds(b)
        P=cell_poly([0]*k+[b]+[0]*(m-k))
        Q=times_q(derivative(derivative(P)))
        for i,t in enumerate(project(Q,m+1,L,U,D)):
            v[i]+=minimum_product(t,-hi,-lo)
    return tuple(v)


def enough(m,dist,L,U,D):
    v=list(reference(m,L,U,D))
    A=[0]*m
    cancelled=0
    for cell,count in dist.items():
        u,w,t=pieces(cell,L,U,D)
        cancelled+=t*count
        for i,x in enumerate(w):
            A[i]+=count*x
        for i,x in enumerate(u):
            v[i]+=count*x
    assert cancelled==m
    # The sum of k times the second derivatives of the binomial masses
    # is zero. Therefore no logarithmic reference terms remain.
    if L==0:
        assert 4*U<=D and A[0]<=0 and log_bounds(4)[0]>SCALE
        lo=U*log_bounds(U,D)[0]//D
        bound=A[0]*log_bounds(U,D)[1]
        for i,x in enumerate(project(A[1:],m+1,L,U,D)):
            v[i]+=minimum_product(x,lo,0)+bound*comb(m+1,i)*D**(m+1)
    else:
        lo,hi=log_bounds(L,D)[0],log_bounds(U,D)[1]
        for i,x in enumerate(project(A,m+1,L,U,D)):
            v[i]+=minimum_product(x,lo,hi)
    return min(v)>0


def verify(w,counts):
    dist=cells(w)
    m=len(w)
    todo=[(0,1,4),(1,2,4)]
    while todo:
        L,U,D=todo.pop()
        if enough(m,dist,L,U,D):
            counts[D]+=1
        elif D>65536:
            raise AssertionError((w,L,U,D))
        else:
            todo.extend([(2*L,L+U,2*D),(L+U,2*U,2*D)])


def main(path):
    counts=Counter()
    start=monotonic()
    done=0
    with open(path,encoding='ascii') as f:
        next(f)
        for line in f:
            w=tuple(map(int,line.split()))
            if min(w)<max(w):
                verify(w,counts)
                done+=1
    print('independent curvature check',len(w),done,sorted(counts.items()),
          'seconds',round(monotonic()-start,2),flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('path')
    args=cli.parse_args()
    if not __debug__: raise RuntimeError('Use Python without optimization')
    main(args.path)
