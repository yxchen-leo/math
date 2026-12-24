"""Computer-assisted test of the 54 case, with exact integer and rational bounds.
See the companion note for the three nested unions and the inequalities.
"""
from fractions import Fraction
from bisect import bisect_left
from math import gcd,prod
from itertools import combinations
import sys
import numpy as np

import verify_progressions as v
import verify_107_109 as old
from layers54 import (K,Q,P45,P63,R52,R60,M,T,CREDIT,W,G,STEP,Y,L,
                       Digits,arrays,lib54,extcaps,ceil_div)

J=(9,18,36,45,63,72,90,99)
assert J==tuple(e for e in range(2,109) if e%9==0 and e%27)
assert all(e%2 and e%9 and gcd(e,70)==1 for e in T)
assert all(e not in T for e in (27,36,45,54,63,72,81,108))
assert L==Y-2-54 and L%54==0 and Y%54==2
assert 0<Q<K and P45<=P63

def volume(g,b):
    # Return (layer, signed weight, k, lo, hi) for lo<x<=hi and k|x
    # in the gcd class g. V=0, X=1, Y=2.
    infinity=max(b.values())
    if gcd(g,70)==1:
        yield 0,CREDIT,1,0,infinity
        yield 0,-CREDIT,3,0,infinity
        yield 1,CREDIT,3,0,infinity
    if g%2==0:
        active=[f for f in J if g%(f//9)==0]
        top=min(L,max(b[f] for f in active))
        # Above top, X and Y agree on this class, so charge D to X.
        if top<L:
            yield 1,K,27,top,L
        yield 2,K,27,0,top
        free=max([0]+[b[f] for f in active if f not in (36,72)])
        if free<top:
            assert g%4==0
            yield 1,Q,9,free,top
            yield 2,-Q,9,free,top
    else:
        hi45=b[45] if g%5==0 else 0
        hi63=b[63] if g%7==0 else 0
        if hi63:
            yield 2,2*P63,9,0,hi63
        if hi45>hi63:
            yield 2,2*P45,9,hi63,hi45

def arithmetic(g):
    n=phi=W//g
    k=1
    for p in (2,5,7,11):
        if n%p==0:
            phi-=phi//p
            k*=2
    return phi,k

def peaks(digits,g,b):
    # Index zero is the empty prefix, index j marks block j-1.
    n=len(digits)
    high=np.arange(1,n+1,dtype=np.int64)*STEP-1
    low=np.maximum(0,high-STEP)
    a=digits[:,0].cumsum()
    z=np.zeros((n,3),dtype=np.int64)
    z[:,0]=a
    z[1:]-=digits[:-1,1:].cumsum(axis=0)
    phi,mult=arithmetic(g)
    for i,r,k,u,t in volume(g,b):
        x=np.maximum(0,np.minimum(high if r>0 else low,t)-u)
        div=k*W
        # The Mobius expansion of the class has mult terms.
        assert int(x[-1])*phi+div<2**63
        if r>0:
            count=(x*phi+div-1)//div+2*mult*(x>0)
        else:
            count=np.maximum(0,(x*phi)//div-2*mult)
        z[:,i]+=r*count
    return np.vstack((np.zeros((1,3),dtype=np.int64),z))

def cutoffs(g,b,scale):
    slots={1:0}
    for e,limit in b.items():
        f=e//gcd(e,scale)
        if f%3==0:continue
        a=gcd(f,W)
        if g%a:continue
        p=f//a
        if p!=1:assert p>=13 and all(p%j for j in range(2,p))
        slots[p]=max(slots.get(p,0),limit)
    return slots

def quantiles(slots):
    # The survival function at x for the ideal cubic approximation is
    # sum 1/p - sum 1/pq + sum 1/pqr, unless a full prefix covers x.
    base=slots[1]
    p1=p2=p3=Fraction(0)
    out=[]
    for limit,p in sorted(((z,p) for p,z in slots.items() if z>base),reverse=True):
        p3+=p2/p
        p2+=p1/p
        p1+=Fraction(1,p)
        assert p1<1
        out.append((p1-p2+p3,limit//STEP+1))
    out.append((Fraction(1),base//STEP+1 if base else 0))
    return out

def ideal(base,b):
    total=0
    for j,g in enumerate(G):
        z=peaks(base[:,:,j],g,b)
        a=np.maximum.accumulate(z[:,0])
        u=[quantiles(cutoffs(g,b,k)) for k in (1,3,9)]
        keys=sorted({t for r in u for t,_ in r})
        left=Fraction(0)
        ans=Fraction(0)
        for t in keys:
            i1,i3,i9=(r[bisect_left(r,(t,-1))][1] for r in u)
            assert 0<=i1<=i3<=i9<len(z)
            # Maximize a(h1)+b(h3)+c(h9) with h1<=h3<=h9.
            prefix=a[:i3+1].copy()
            prefix[i1:]=a[i1]
            mid=np.maximum.accumulate(prefix+z[:i3+1,1])
            score=int(np.max(mid+z[:i3+1,2]))
            if i3<i9:
                score=max(score,int(mid[-1]+z[i3+1:i9+1,2].max()))
            ans+=(t-left)*score
            left=t
        assert left==1
        total+=ceil_div(ans.numerator,ans.denominator)
    return total

def volume_fees(b,caps):
    # For each m=p,pq,pqr the oscillation from one 1_{u|x} is <=m-1.
    mass=0
    for g in G:
        a,k=arithmetic(g)
        mass+=k*sum(abs(r) for _,r,_,_,_ in volume(g,b))
    total=0
    for z in (1,2,3):
        for sub in combinations(caps,z):
            m=prod(sub)
            total+=ceil_div(mass*(m-1),m)
    # The V credit is nonnegative. The only negative ordinary term
    # left in the pointwise fourth-order correction is -Q on 9-multiples.
    fourth=Q*sum(min(L,min(caps[p] for p in t))//(9*prod(t)) for t in combinations(caps,4))
    print('ordinary fees',total,fourth,flush=True)
    return total+fourth

def target(b):
    prices,_=arrays()
    hist=old.histogram(54,L)
    assert int(hist.sum())==L//54==37_037_037_036
    assert int(hist[45])==8_922_790_944
    # C107 can buy at most one 108 output with the supplied bounds.
    small=old.source_caps(b)[108]
    assert small<=1
    debit=int(prices[3]@hist)
    # For a union of T-progressions the density projection error follows
    # by inclusion-exclusion. Each intersection is an interval of multiples
    # coprime in step to 70, with at most eight floor errors in its projection.
    projection=8*CREDIT*(2**len(T)-1)
    # The imbalance of two odd progressions costs at most one on their union.
    parity=P63
    budget=R52*(b[53]//53)+R60*(b[61]//61)+int(prices[3,45])*(b[46]//46)
    result=budget-debit+K*small+projection+parity
    print('outside unions',budget,debit,small,projection,parity,'total',result,flush=True)
    return result

def verify(lib):
    raw,ys=old.candidates(old.baselines())
    b=v.replay_cuts(old.tighten({e:t//e*e for e,t in raw.items()},ys,18))
    assert b[54]==L and ys[54]==L+54
    caps=extcaps(b)
    c=Digits(lib)
    c.start(max(b.values()))
    pre=target(b)+volume_fees(b,caps)
    peak=ideal(c.base,b)
    print('ideal',peak,'before digit errors',(pre+peak)//K,flush=True)
    fees=c.charges(caps)
    upper=(pre+peak+fees)//K
    print('d=54 need',L//54,'available',upper,'gap',L//54-upper,flush=True)
    assert upper<L//54

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        verify(lib54(sys.argv[2]))
    else:
        v.compile_and_verify('layers54.c',__file__)
