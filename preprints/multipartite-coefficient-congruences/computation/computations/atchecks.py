"""Independent exact regular-matrix enumeration, plus exterior checks.
Run python -B atchecks.py. Increase --max to 16 to test larger examples.
"""
from functools import lru_cache
from math import comb
from itertools import combinations
from argparse import ArgumentParser
import at4

def binary(n):
    """A(2,n) counts half the binary n by n tables with all margins n/2."""
    h=n//2
    @lru_cache(None)
    def visit(hist):
        rem=sum(i*c for i,c in enumerate(hist))//h
        if rem==0:return 1
        if rem==1:return int(hist[1]==h)
        z=list(hist)
        def assign(i,left):
            if i==0:return visit(tuple(z)) if left==0 else 0
            total=0
            for j in range(hist[i] if i==rem else 0,min(left,hist[i])+1):
                z[i]-=j;z[i-1]+=j
                total+=comb(hist[i],j)*assign(i-1,left-j)
                z[i]+=j;z[i-1]-=j
            return total
        return assign(min(h,rem),h)
    a=visit((0,)*h+(n,))
    assert a%2==0
    return a//2

def general(k,n):
    """Slow exterior computation. Uses all interlacing chains, even for n=4."""
    N=k*n
    r=(k-1)*n//2
    @lru_cache(None)
    def gt(t):
        l=len(t)
        assert sum(t)==r*l
        if l==1:return 1
        def step(u):
            a=len(u)
            z=(l-1)*r-sum(u)
            if a==l-2:return gt(u+(z,)) if t[-2]<=z<=t[-1] else 0
            return sum(step(u+(b,))for b in range(t[a],t[a+1]+1)
                       if sum(t[a+1:-1])<=z-b<=sum(t[a+2:]))
        return step(())
    rows=[[]for _ in range(N)]
    for s in combinations(range(N),n-1):
        z=n*(N-1)//2-sum(s)
        if s[-1]<z<N:
            t=s+(z,)
            d=gt(tuple(v-i for i,v in enumerate(t)))
            mask=sum(1<<i for i in t)
            rows[t[0]].append((t,mask,d))
    @lru_cache(None)
    def f(x):
        if not x:return 1
        a=(x&-x).bit_length()-1
        v=0
        for t,mask,d in rows[a]:
            if x&mask!=mask:continue
            y=x^mask
            s=sum((y&((1<<j)-1)).bit_count()for j in t)
            v+=(-1)**s*d*f(y)
        return v
    return f((1<<N)-1)

def main():
    p=ArgumentParser()
    p.add_argument('--max',type=int,default=12)
    p.add_argument('--at8',action='store_true')
    args=p.parse_args()
    b={}
    for n in range(2,args.max+1,2):
        v=b[n]=binary(n)
        if n<=8:assert general(2,n)==v
        print('A(2,%d) ='%n,v)
        for q in range(2,n//2+1):
            if n%(2*q) or any(q%a==0 for a in range(2,q)):continue
            d=v-b[n//q]
            assert d%(q*q)==0
            j=0
            while d and d%q==0:j+=1;d//=q
            print(' p=%d, v_p(diff)=%s'%(q,j if d else 'infinite'))
    assert b[6]==148600 and (b[6]-b[2])%27
    for k in range(2,8):
        v=at4.coeff(k)[0]
        print('A(%d,4) ='%k,v)
        assert general(k,2)==1
        if k<=4:assert general(k,4)==v
        assert v%4==1
    assert at4.coeff(6)[0]%121==77
    assert general(3,6)==23989077721000
    assert general(3,6)%9==1
    if args.at8:
        v=general(3,8)
        print('A(3,8) =',v)
        assert (v-general(3,4))%4==0
    print("PASS")
if __name__=='__main__': main()
