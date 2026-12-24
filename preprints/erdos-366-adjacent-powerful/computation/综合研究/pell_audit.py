"""Independent Pell arithmetic for the retained rows and a full reference prefix.
No class group computations. Every reported obstruction is an exact divisibility
check, a nonsquare residue or a strict consecutive-square inequality.
"""
from math import gcd,isqrt,prod
import json
import argparse
from pathlib import Path

from pell_search import Library,sha,report,HERE,lower_priority


def reference(d):
    """Build actual convergents and stop at norm +1 or -1."""
    t=isqrt(d)
    assert d>t*t
    p,q=0,1
    x0,x1=0,1
    y0,y1=1,0
    k=0
    while True:
        k+=1
        a=(p+t)//q
        x0,x1=x1,a*x1+x0
        y0,y1=y1,a*y1+y0
        n=x1*x1-d*y1*y1
        if abs(n)==1:
            break
        p=a*q-p
        q,s=divmod(d-p*p,q)
        assert q>0 and not s and abs(n)==q
    assert n==(-1)**k
    if n==-1:
        x1,y1=x1*x1+d*y1*y1,2*x1*y1
    assert x1*x1==1+d*y1*y1
    return k,x1,y1


def primes(t):
    sieve=bytearray([1])*(t+1)
    for p in range(2,isqrt(t)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((t-p*p)//p+1)
    return [p for p in range(2,t+1) if sieve[p]]


def term(x,p,l):
    # Independent trace via powering X + sqrt(X^2-1) over Z/lZ, for comparison
    # use Lucas half-traces U_h+U_(h+1) divided by X+1 if possible.
    # Instead work with Chebyshev U_h - U_(h-1): no division, including X=-1.
    h=p//2
    def mult(a,b):
        u,v=a
        r,s=b
        return ((u*r-v*s)%l,(u*s+v*r+2*x*v*s)%l)
    a=(1,0)
    b=(0,1)
    while h:
        if h&1:a=mult(a,b)
        b=mult(b,b)
        h//=2
    return (a[0]+a[1]*(2*x-1))%l


def prefix(limit,ps,lib):
    free=bytearray([1])*(limit+1)
    for t in range(2,isqrt(limit)+1):
        free[t*t::t*t]=bytes(limit//(t*t))
    small=set(p for p in ps if p<=limit)
    tests=[p for p in ps if p<=499 and p>2]
    assert len(tests)==94
    stats=[0]*12
    keep=[]
    groups=[]
    for p in tests:
        if not groups or prod(groups[-1])*p>=2**47:
            groups.append([])
        groups[-1].append(p)
    for d in range(2,limit+1):
        if not free[d]:continue
        k,x,y=reference(d)
        j=d//gcd(d,y)
        a,b=x%(2*d),y%(2*d)
        assert lib.entry(d)==[k,a,b,j]
        stats[0]+=1
        stats[1]+=k
        stats[2]+=j
        stats[3]+=d*(a+3*b)
        if j==1:stats[6]+=1
        else:
            if j not in small:continue
            stats[4]+=1
            if not x%2 or j>3 and (d==j or x%j!=1):continue
            stats[5]+=1
            miss=False
            for g in groups:
                stats[8]+=k
                for l in g:
                    stats[9]+=1
                    u=term(x%l,j,l)
                    if pow(u,(l-1)//2,l)==l-1:
                        stats[10]+=l
                        miss=True
                        break
                if miss:break
            if miss:continue
        stats[7]+=1
        keep.append([d,j,k,a,b])
    stats[11]=len(tests)
    row=lib.chunk(2,limit)
    assert row[2]==stats and row[3]==keep,(row,stats,keep)
    return dict(limit=limit,matches=stats[0],stats=stats,retained=keep)


def obstruction(n,m,ps):
    assert 0<n and n+1==m
    for p in ps:
        for b,z,k in [('n',n,2),('m',m,3)]:
            if not z%p and z%(p**k):
                return [b,p,z%(p**k)]
    raise ArithmeticError(('did not find a small prime obstruction',m.bit_length()))


def check_row(row,ps):
    d,j,k,x,y=row
    assert all(d%(l*l) for l in range(2,isqrt(d)+1))
    n,U,V=reference(d)
    assert n==k and U%(2*d)==x and V%(2*d)==y and d//gcd(d,V)==j
    item=dict(D=d,J=j,period=k,U_bits=U.bit_length())
    if j==1:
        if U%2:
            item['odd_base']=obstruction((U-1)//2,(U+1)//2,ps)
        else:
            item['odd_base']='even trace coordinate'
        item['square_base']=obstruction(U*U-1,U*U,ps)
        T=2*U*U-1
        t=isqrt(T)
        assert t*t<T<(t+1)**2
        item['second_coordinate_nonsquare']=True
    else:
        assert U%2 and j%2 and j>=3 and all(j%i for i in range(2,isqrt(j)+1))
        l=next((p for p in ps if p>499 and pow(term(U%p,j,p),(p-1)//2,p)==p-1),None)
        if l:
            item['extra_nonresidue']=l
        else:
            assert j<10000
            r,s=1,2*U-1
            for _ in range(1,j//2):
                r,s=s,2*U*s-r
            m=(U+1)//2*s*s
            # Check the lift a second time by direct Pell multiplication.
            a,b=1,0
            for _ in range(j):
                a,b=a*U+d*b*V,a*V+b*U
            assert a==2*m-1
            item['lift']=obstruction(m-1,m,ps)
    return item


if __name__=='__main__':
    assert __debug__
    lower_priority()
    p=argparse.ArgumentParser()
    for name in ('lib','journal','out','report'):
        p.add_argument('--'+name,required=True,type=Path)
    p.add_argument('--prefix',type=int,default=100001)
    a=p.parse_args()
    with a.journal.open('rb') as f:
        h=json.loads(next(f))
        rows=list(map(json.loads,f))
    assert h['first']==2 and h['C']==sha(HERE/'pell.c') and h['py']==sha(HERE/'pell_search.py')
    assert a.prefix<=1000000
    r=report(h,rows,sha(a.journal))
    assert r==json.loads(a.report.read_bytes())
    lib=Library(a.lib)
    ps=primes(max(100000,a.prefix))
    output=dict(verified_range=[h['first'],h['last']],report=sha(a.report),checker=sha(Path(__file__)),
                prefix=prefix(a.prefix,ps,lib),proofs=[check_row(t,ps) for t in r['retained']])
    a.out.write_text(json.dumps(output,indent=2)+'\n',encoding='utf8',newline='\n')
    print(output['prefix']['matches'],'reference units and',len(output['proofs']),'exceptions verified')
    print(*output['proofs'],sep='\n')
