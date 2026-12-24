"""Check a certificate of shifts using plain Python arbitrary precision integers.
The input only picks a shift, a starting point and a length for each R.
The gcd, states and all transitions are recomputed here.
"""
import csv,gzip
from math import gcd
from pathlib import Path
from collections import Counter

def require(x,*msg):
    if not x:
        raise ArithmeticError(msg)

def odd(x):
    return x//(x&-x) if x else 0

def check(r,h,H,steps):
    require(r>=96 and 0<h<=r-8 and h%2 and H>=-1 and steps>0,r,h,H,steps)
    if H==-1:
        start=1
        S={(z+(1<<k),p) for k in range((6*r+15).bit_length())
           for z in (0,r) for p in (0,1)}
    else:
        start=-r-H
        S={(-t,p) for t in range(1,6*(H+7)) for p in (0,1)}
    q=1<<(r//3)
    require(-q<start and start+steps<=q,r,start,steps)
    count=0
    for i in range(start,start+steps):
        m=odd(abs(i))
        v=(i-h)&(h-i)
        T=set()
        count+=len(S)
        for y,p in S:
            if i==0 and y==0:
                continue  # would be a reset in an interval without resets
            d=gcd(y,m) if i else odd(abs(y))
            if p or v==1:
                if d==1:
                    T.add((y+i+r,(p+i+r+1)%2))
                else:
                    T.add((y//d,p))
            elif not y:
                T.update(((0,0),(0,1)))  # allowed overestimate
            else:
                z=y//d
                t=2
                while z%2==0 and (i-h)%t==0:
                    z//=2
                    T.add((z,1))
                    if t==v:
                        T.add((z,0))
                    t*=2
        S=T if i+1>-r else {(z,p) for z,p in T if z<0}
        if not S:
            return i-start+1,count
    raise ArithmeticError(('unexcluded parameter',r,h,H,steps,len(S)))

def verify(path,lo,hi):
    total=0;cnt=Counter();worst=(0,0);latest=(0,0)
    with gzip.open(path,'rt',encoding='ascii',newline='') as src:
        records=csv.reader(src)
        require(next(records)==['R','h','H','steps'],'wrong header')
        for r in range(lo,hi+1):
            n,h,H,d=map(int,next(records))
            require(n==r,'missing row',r,n)
            t,c=check(r,h,H,d)
            total+=c;cnt[H]+=1
            worst=max(worst,(c,r));latest=max(latest,(t,r))
            if r%10000==0 or t>5000:
                print('through',r,'states',total,'longest',latest,flush=True)
        require(next(records,None) is None,'trailing data')
    print('complete',lo,hi,'cases',hi-lo+1,'states',total,'peak',worst,
          'longest',latest,'H frequencies',sorted(cnt.items()),flush=True)

if __name__=='__main__':
    verify(Path(__file__).with_name('shifts-151-100000.csv.gz'),151,100000)

