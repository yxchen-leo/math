"""Regression checks for 任意表示上限的非中心估计.md. No -O.
Only the algebraic identities and the indicated scalar inequalities are tested.
The analytic argument in the paper is independent of these finite checks.
"""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb,factorial,isqrt
from collections import defaultdict
import json
from audit_kernel import loglo

if not __debug__:
    raise RuntimeError('assertions must be enabled')

def constants():
    # Enclosures for e obtained by the exponential series, pi via
    # Machin's identity and alternating Taylor series.
    n=12
    elo=sum(Q(1,factorial(i)) for i in range(n+1))
    ehi=elo+Q(n+2,(n+1)*factorial(n+1))
    def arct(x,k):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(k))
    pilo=16*arct(Q(1,5),8)-4*arct(Q(1,239),3)
    pihi=16*arct(Q(1,5),9)-4*arct(Q(1,239),2)
    assert 3<pilo<pihi<4 and Q(8,3)<elo<ehi<3 and elo**2>7
    assert 2*ehi**2<5*pilo and 8*ehi**2<6*pilo**2
    assert Q(1,1)/(1-Q(1,32))<Q(21,20)  # cosh(1/4)
    assert Q(8,3)*Q(1,1)<3 and Q(100,441)>Q(2,9)
    assert Q(4,3)*Q(21,10)<3
    assert Q(3,2)*(1+Q(1,4))<=2
    L=Q(4,3)
    assert loglo(Q(4))>L and -loglo(Q(1,2))<Q(7,10)
    assert L+Q(7,10)+Q(9,4)*L+Q(1,32)<4*L
    # All remaining terms decrease after dividing the sums by L^3.
    a=Q(3,8)
    jbound=3+Q(9,8)*(a/(1-a)/L+2*a/(1-a)**2/L**2+
                       a*(1+a)/(1-a)**3/L**3)
    b=Q(1,7)
    lbound=6*(1+b)/(1-b)**3
    assert jbound<7 and lbound<11
    assert 448*7*11+2<35000
    return dict(j_bound=str(jbound),l_bound=str(lbound),
                total=448*7*11+2,loose_constant=35000)

def cheb(n,t):
    x,y=Q(1),t
    for i in range(n):
        x,y=y,2*t*y-x
    return x

def newton():
    checked=0
    for R in list(range(2,19))+[31,32,59]:
        v=isqrt(R-1)+1
        prev=[Q(0)]*R
        for l in range(4):
            n=(l+1)*v
            den=cheb(n,Q(R+1,R-1))
            P=[1-cheb(n,Q(R+1-2*k,R-1))/den for k in range(R)]
            assert P[0]==0
            assert all(abs(p-1)<=Q(2,7**(l+1)) for p in P[1:])
            B=[x-y for x,y in zip(P,prev)]
            delta=[sum((-1)**(k-i)*comb(k,i)*B[i] for i in range(k+1)) for k in range(R)]
            assert all(x==0 for x in delta[n+1:])
            for c in range(R):
                for a in range(c+1):
                    val=sum(delta[k]*(comb(c,k)-comb(a,k)) for k in range(1,min(c,n)+1))
                    assert val==B[c]-B[a]
                    checked+=1
            prev=P
    return checked

def events(w):
    # Conditional on a deterministic collection of marked replacements.
    # Compare direct counting and the Newton expansion before averaging marks.
    m=len(w)
    replacements=[]
    for sig in product((-1,0,1),repeat=m):
        if not any(sig) or sum(x*y for x,y in zip(sig,w)):continue
        need=sum((x==-1)<<i for i,x in enumerate(sig))
        mask=sum((x!=0)<<i for i,x in enumerate(sig))
        replacements.append((mask,need))
    p=Q(1,5); q=1-p
    cnt=0
    for delta in (1,2,3):
        marked=replacements[::delta]
        for upper in range(2,m+1):
            active=[(s,b) for s,b in marked if s.bit_count()<=upper]
            for k in range(1,4):
                tab=Q(0)
                for a in range(1<<m):
                    num=sum((s&a)==b for s,b in active)
                    prev=sum((s&a)==b and s.bit_count()<upper for s,b in active)
                    tab+=p**a.bit_count()*q**(m-a.bit_count())*(comb(num,k)-comb(prev,k))
                alt=Q(0)
                for selected in combinations(active,k):
                    if all(s.bit_count()<upper for s,b in selected):continue
                    M=need=0
                    for s,b in selected:
                        M|=s
                        need|=b
                    if all((need&s)==b for s,b in selected):
                        assert M.bit_count()<=k*upper
                        alt+=p**need.bit_count()*q**(M.bit_count()-need.bit_count())
                assert tab==alt
                cnt+=1
    return cnt

def deriv():
    # For t=3/5 and sin alpha=t, dp/dalpha=-2/5, d^2p/dalpha^2=t/2.
    # Test the exact chain rule and the two complex-modulus identities.
    ct=0
    for a,b in [(3,4),(5,12),(7,24)]:
        r=isqrt(a*a+b*b)
        t=Q(a,r); c=Q(b,r)
        p=(1-t)/2
        for n in range(1,41):
            x=n*p**(n-1); y=n*(n-1)*p**(n-2)
            assert y*p*(1-p)==y*(c/2)**2+x*t/2+t/c*x*(-c/2)
            ct+=1
        for k in [Q(1),Q(9,8),Q(4,3),Q(3)]:
            ch,sh=(k+1/k)/2,(k-1/k)/2
            for j in (1,-1):
                assert (1+j*t*ch)**2+(c*sh)**2==(ch+j*t)**2
                ct+=1
    return ct

if __name__=='__main__':
    print(json.dumps(dict(checks='passed',constants=constants(),
          newton_differences=newton(),chain_and_modulus=deriv(),
          marked_intersections=sum(events(w) for w in
                [(1,1,2),(1,1,-2,3),(1,2,3,4,5),(-1,1,-2,2,3)]))))
