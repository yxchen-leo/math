"""Exact independent checks of the two odd-cycle matrices. Python 3.10+, stdlib."""
from itertools import product
from math import gcd
from pathlib import Path
import json

def bareiss(A):
    rows = [r[:] for r in A]
    n, sign, den = len(A), 1, 1
    for k in range(n-1):
        if not rows[k][k]:
            i = next((i for i in range(k+1,n) if rows[i][k]), None)
            if i is None:
                return 0
            rows[k], rows[i] = rows[i], rows[k]
            sign *= -1
        b = rows[k]
        for a in rows[k+1:]:
            v = a[k]
            if v or den != b[k]:
                for j in range(k+1,n):
                    a[j], rem = divmod(a[j]*b[k]-v*b[j], den)
                    assert rem == 0
        den = b[k]
    return sign*rows[-1][-1]

def rank_mod(A,p):
    a=[r[:] for r in A]
    r=0
    for j in range(len(a[0])):
        idx=next((i for i in range(r,len(a)) if a[i][j]%p),None)
        if idx is None:
            continue
        a[r],a[idx]=a[idx],a[r]
        b=a[r]
        inv=pow(b[j],-1,p)
        for i in range(r+1,len(a)):
            t=a[i][j]*inv%p
            if t:
                a[i][j:]=[(x-t*y)%p for x,y in zip(a[i][j:],b[j:])]
        r+=1
    return r

def primes(n):
    d=2
    while d*d<=n:
        if n%d==0:
            yield d
            while n%d==0:n//=d
        d+=1
    if n>1:yield n

def matrix(n,flipped):
    # Build every E_i tensor E_j directly in the original (x,y) coordinates.
    A=[[0]*(n*n) for _ in range(n*n)]
    for i,j in product(range(n),repeat=2):
        if (j-i)%n in (0,2):
            continue
        c=-1 if flipped and (i,j)==(0,1) else 1
        for r,s in product(range(2),repeat=2):
            a=((i+r)%n)*n+(j+s)%n
            b=((i+1-r)%n)*n+(j+1-s)%n
            A[a][b]+=(-1)**(r+s)*c
    assert all(A[i][i]==0 for i in range(n*n)) and A==list(map(list,zip(*A)))
    return A

def check(n):
    h=(n-1)//2
    target=(-2*(n-2),(-1)**(h+1)*2*(h*h+(h-1)**2))
    results=[]
    for flip in (False,True):
        A=matrix(n,flip)
        d=bareiss(A)
        assert d==target[flip],(n,flip,d)
        ranks={str(p):rank_mod(A,p) for p in sorted(set(primes(abs(d)))|{2,3,5})}
        assert all(r==n*n-int(d%int(p)==0) for p,r in ranks.items())
        results.append(dict(det=d,ranks=ranks))
    assert gcd(*target)==2
    return dict(n=n,X=results[0],Y=results[1])

if __name__=='__main__':
    answers=[check(n) for n in range(3,20,2)]
    raw=json.dumps(answers,ensure_ascii=False,indent=2)+'\n'
    f=Path(__file__).with_name('odd_cycle_data.json')
    if f.exists():assert f.read_text(encoding='utf8')==raw
    else:f.write_text(raw,encoding='utf8')
    print([(a['n'],a['X']['det'],a['Y']['det']) for a in answers])
