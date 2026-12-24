"""Exact checks for chains of successive positive displacements."""
from fractions import Fraction
from itertools import product
from random import Random


def terminal(gaps,L):
    s=cost=H=0
    for h in reversed(gaps):
        s+=1<<H
        cost+=H<<H
        H+=h
    q=1<<(H+1)
    t=(cost-2-(H<<H))*pow(s-(1<<H),-1,q)%q
    assert ((s-(1<<H))*t-cost+2+(H<<H))%q==0
    return L+(t-L)%q


def chain(gaps,T):
    t,w=T,2
    ans=[(t,w)]
    for h in reversed(gaps):
        v,r=divmod(t+w,1<<h)
        assert r==0 and 2<=v<t-h and w<t
        t,w=t-h,v
        ans.append((t,w))
    assert (t-w)%2==0 and w>=4
    return ans[::-1]


def check(ans):
    m,v=ans[0]
    n,x=m-1,(m+2-v)//2
    assert 1<=x<=n
    y=z=x
    pos=[]
    T=ans[-1][0]
    for t in range(n+1,T+1):
        d=t+1-2*y
        y=2*y-t*(d<=0)
        z=(2*z)%t
        if d>0:
            pos.append((t,d+1))
        assert (d==1)==(t==T)==(z==0)
    assert pos==ans
    for (m,u),(t,v),(T,w) in zip(pos,pos[1:],pos[2:]):
        h,k=t-m,T-t
        if u>=v:
            assert h<=k
        if h==k:
            assert v-w==((u-v)<<h)+h
    return n,x


def exhaustive():
    count=0
    for J in range(1,6):
        for gaps in product(range(2,7), repeat=J):
            T=terminal(gaps,1<<(sum(gaps)+4))
            check(chain(gaps,T))
            count+=1
    print("prescribed gap tables",count)


def exponents():
    for J in (1,2,3,4,6,8,12,16,24,32):
        denom=2*J*J
        L=4*denom+16
        deficits=[J+j for j in range(J)]
        gaps=[(d*(L+1)+denom-1)//denom+2 for d in deficits]
        T=terminal(gaps,1<<L)
        assert T<2<<L and sum(gaps)<L
        a=chain(gaps,T)
        n,x=check(a)
        assert all(v>w for (m,v),(t,w) in zip(a,a[1:]))
        for j,(m,v) in enumerate(a[:-1]):
            d=deficits[j]
            # Use the stronger bounds from the construction, without raising
            # integers of thousands of bits to an unnecessarily large power.
            assert (v<<gaps[j])>=T//2
            assert (v<<gaps[j])<=2*T
            assert gaps[j]*denom>=d*(L+1)+2*denom
            assert gaps[j]*denom<=d*(L+1)+3*denom
            if J<=8:
                assert (v-1)**denom<=m**(denom-d)<=(64*(v-1))**denom
        if J<=3: print("example",J,gaps,n,x,[(m,v-1) for m,v in a])
    print("largest exponent table",J,"levels,",sum(gaps),"steps")


def matrix():
    # Test the separation argument on synthetic increasing gaps. These
    # tables intentionally do not assume the contradictory divisibilities.
    rng=Random(171)
    count=0
    for p in (1,2,3,5,8,11):
        s=16*(p+2)
        L=2*p+(3*p-1)*s
        for t in range(4):
            w=200*p
            g=16*p*w
            m=[0]
            for i in range(L):
                h=g+i//(p+2) if not t else g+2*(i//(p+2))
                assert h<=g+w
                m.append(m[-1]+h)
            rows=[1+j*s for j in range(3*p)]
            A=[[r*(g+w)-(m[i+r]-m[i]) for r in range(2*p)] for i in rows]
            B=[[m[i+r]+rng.randrange(3) for r in range(p)] for i in rows]
            spans={}
            groups=[]
            for r in reversed(range(2*p)):
                spans[r]=len(groups)
                groups+=[r]*(1+(r<p))
            c=[0]
            for r in range(1,2*p):
                b=spans[r-1]-1
                c.append(c[-1]+8-(A[b][r]-A[b][r-1]))
            for j,r in enumerate(groups):
                off=0
                for k in range(2*p):
                    if k==r: continue
                    exp=A[j][k]+c[k]-A[j][r]-c[r]
                    assert exp<=-8*abs(k-r)
                    z=Fraction(1,1<<(-exp))
                    if k<p:
                        b=spans[k]
                        lo,hi=B[b][k],B[b+1][k]
                        assert hi>lo
                        z*=(abs(B[j][k]-lo)+abs(B[j][k]-hi))
                        z/=hi-lo
                    off+=z
                assert off<1
            count+=1
    print("paired matrix tests",count)


if __name__=="__main__":
    exhaustive()
    exponents()
    matrix()
    print("ok")
