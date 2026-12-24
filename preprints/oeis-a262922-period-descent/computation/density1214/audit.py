"""Independent check of an entire collection of CRT certificates.
No nonstandard libraries or floating point decisions.  See the accompanying proof.
Usage: python density1214/audit.py path-to-table.gz
     or python density1214/audit.py uncompressed-search-output
"""
from pathlib import Path
from math import gcd,prod,isqrt
from fractions import Fraction
from functools import cache
from collections import Counter,defaultdict
import sys,gzip

def require(x,*msg):
    if not x:
        raise ArithmeticError(msg)

@cache
def next_power(q,U):
    require(q>=3 and q%2 and all(q%d for d in range(2,isqrt(q)+1)),q)
    m=q
    while U%m==0:
        m*=q
    return m

@cache
def odd_divisors(a):
    return [m for m in range(1,a+1,2) if a%m==0]

def check(U,r,a,H,J,bans):
    require(0<=r<2*U and 0<=a<512 and (r-a)%2==1 and 0<H<=256 and 0<J<=256,r,a,H,J)
    # R >= 100001.  We take h=a+16384-(R mod 16384), 0<h<=R-8.
    # The 2-part of gcd(X,K+t-R) is <16384 whenever y != 0.
    avoid=defaultdict(list)
    excluded=defaultdict(set)
    for q,s in bans:
        m=next_power(q,U)
        require(0<=s<m and (r-s)%(m//q)==0,q,s,r)
        require(s not in excluded[q],'duplicate',q,s,r)
        excluded[q].add(s)
        for t in range((s+H)%m-H,J,m):
            avoid[t].append(m)
    density=Fraction(prod(q-len(v) for q,v in excluded.items()),prod(excluded))
    require(density>0,r)
    states={(y,p) for y in range(1-6*(H+7),0) for p in (0,1)}
    work=0
    for t in range(-H,J):
        if not states:
            return density,work,t
        next_states=set()
        work+=len(states)
        known=gcd(r-t,U)
        tests=avoid.get(t,())
        v=gcd(t-a,16384)
        for y,b in states:
            require(y!=0,r,t,a,H,J,'zero')
            d=gcd(known,y)
            # m ranges directly over all possible ODD PARTS of the actual gcd.
            for m in odd_divisors(abs(y)):
                if gcd(m,U)!=d or (tests and any(m%z==0 for z in tests)):
                    continue
                if b==1 or v==1:
                    if m==1:
                        next_states.add((y+t,(b+t+1)%2))
                    else:
                        next_states.add((y//m,b))
                else:
                    e=gcd(y,v)
                    if e==v:
                        next_states.add((y//(m*v),0))
                    while e>1:
                        next_states.add((y//(m*e),1))
                        e//=2
        lo=-6*(7+max(0,-1-t))
        hi=6*max(0,1+t)
        states={(z,b) for z,b in next_states if lo<z<hi}
    require(not states,'survival',r,a,H,J,len(states))
    return density,work,J

def records(path):
    with (gzip.open if str(path).endswith('.gz') else open)(path,'rt',encoding='ascii') as f:
        header=next(f).split()
        require(header[0]=='#' and header[1].startswith('U='),'header')
        U=int(header[1][2:])
        require(U>=1 and U%2==1,'odd U')
        for line in f:
            if not line.strip() or line.startswith('#'):
                continue
            r,a,H,J,_work,_score,*constraints=line.split()
            yield U,int(r),int(a),int(H),int(J),[tuple(map(int,x.split(':'))) for x in constraints]

def verify(path):
    seen=set()
    total=[Fraction(),Fraction()]
    count=0
    max_work=(0,0)
    num=Counter()
    for U,r,a,H,J,bans in records(path):
        if not seen:
            original=U
        require(U==original and r not in seen,'overlap',r)
        seen.add(r)
        density,work,stop=check(U,r,a,H,J,bans)
        total[r%2]+=density
        count+=work
        max_work=max(max_work,(work,r))
        num[(H,J)]+=1
        if len(seen)%2000==0:
            print('certificates',len(seen),'states',count,'r',r,flush=True)
    require(len(seen)>0,'empty table')
    s=sum(total)/(2*U)
    print('base modulus',2*U,'certificates',len(seen),'states',count,'max_work',max_work,'ranges',sorted(num.items()))
    print('density',s)
    print('floors times 10^12: total, even conditional, odd conditional',
          *[int(10**12*x) for x in (s,total[0]/U,total[1]/U)],flush=True)

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('sieve.txt.gz'))

