"""Exact finite-period search for an arithmetic return, without a height cutoff."""
from math import gcd
from collections import Counter
import time,sys
def masks(n):
    # h0,h1,h2 are odd. Any even h stands alone, at least three
    # positions from any other even h (including across the period).
    def gen(h):
        if len(h)==n:
            if not all(h): yield tuple(h)
            return
        yield from gen(h+[1])
        if h[-2:]==[1,1]:yield from gen(h+[0])
    yield from gen([1,1,1])

def detpass(x,n,r):
    D=0
    for i in range(n):
        a,b,c=x[i],x[(i+1)%n],x[(i+2)%n]
        g=(a+b)//c
        if (a+b)%c or gcd(a,b)!=1 or g%2!=(a+b)%2:return
        if not D and c!=1:return
        if D%g:return
        if (D+a+b)%2:return
        D=g*b-D//g
    if D==0:
        r['det']+=1
        print('CHECK',x,flush=True)
def last(lo,hi,K,z,B,m,bit,A,bits,r):
    # (K*g-z)*w=B. Enumerate small g, then large g via the
    # decreasing complementary factor w in a residue class.
    R,M=bit,2
    if hi-lo>=40:
        for (p,q),s in zip(A,bits):
            # p*(R+M*i)+q=K*s mod 2*K.
            a=p*M;b=K*s-q-p*R
            d=gcd(a,2*K)
            if b%d:return
            v=2*K//d
            if v>1:
                R+=M*((b//d)*pow(a//d,-1,v)%v)
                M*=v
        step=0
        while lo+2*step<=hi:
            cut=lo+2*step
            high=B//(K*cut-z)
            if high<m+M*(step+2):
                for w in range(m+(R-m)%M,high+1,M):
                    r['attempt']+=1
                    if B%w:continue
                    g,rem=divmod(B//w+z,K)
                    if rem==0 and cut<=g<=hi and (g-cut)%2==0:yield w
                hi=cut-2
                break
            step=max(1,step*2)
    for g in range(lo,hi+1,2):
        r['attempt']+=1
        w,rem=divmod(B,K*g-z)
        if not rem and w>=m and w%2==bit:yield w

def solve(n):
    t=time.monotonic();r=Counter()
    for bits in masks(n):
        r['masks']+=1
        par=[(bits[i-1]+bits[i-2])%2 for i in range(n)]
        nd=tuple(i for i in range(n) if i!=2)
        start=[tuple(int(i==j) for j in nd+(2,)) for i in range(n)]
        def visit(R,A,K,L):
            k=len(R);r[k]+=1
            m=1
            for v,row in enumerate(A):
                lb=3 if v==0 or v==1 else 2-bits[v]
                if row[-1]<lb*K:
                    z=sum(row[:-1])
                    if not z:return
                    m=max(m,(lb*K-row[-1]+z-1)//z)
            priority=L.copy()
            for j,i in enumerate(R):
                vec=tuple(a+b for a,b in zip(A[i-1],A[i-2]))
                z=vec[j]
                lo=max(L[i],z//K+1)
                hi=(sum(vec[:-1])*m+vec[-1])//(K*m)
                lo+=(lo+par[i])%2
                if lo>hi:continue
                r['bound']=max(r['bound'],hi)
                other=R[:j]+R[j+1:]
                if k==1:
                    assert vec[-1]>0
                    for w in last(lo,hi,K,z,vec[-1],m,bits[i],A,bits,r):
                        x=tuple((p*w+q)//K for p,q in A)
                        if any(p*w+q!=u*K or u%2!=bit for (p,q),u,bit in zip(A,x,bits)):continue
                        if min(x)<1 or min(x[:2])<3 or x[2]!=1:continue
                        if any(u==1 and x[v-1]==1 for v,u in enumerate(x)):continue
                        if any((x[v-1]+x[v-2])%u for v,u in enumerate(x)):continue
                        if any((x[v-1]+x[v-2])//u%2!=par[v] for v,u in enumerate(x)):continue
                        r['cyclic']+=1
                        r['height']=max(r['height'],max(x))
                        detpass(x,n,r)
                    return
                T=vec[:j]+vec[j+1:]
                for g in range(lo,hi+1,2):
                    h=K*g-z
                    N=[]
                    for u,v in enumerate(A):
                        raw=tuple(b*h+a*v[j] for a,b in zip(T,v[:j]+v[j+1:]))
                        assert all(c%K==0 for c in raw)
                        w=tuple(c//K for c in raw)
                        if (sum(b*bits[l] for b,l in zip(w,other))+w[-1]-h*bits[u])%2:break
                        N.append(w)
                    else:
                        visit(other,N,h,priority)
                priority[i]=hi+1
        visit(nd,start,1,[2-z for z in par])
    print('closed',r['det'],'n',n,'sec',round(time.monotonic()-t,3),'stats',dict(r),flush=True)
if __name__=='__main__':
    for n in range(int(sys.argv[1]),int(sys.argv[2])+1):solve(n)
