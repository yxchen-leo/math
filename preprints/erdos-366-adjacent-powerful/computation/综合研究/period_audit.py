"""Integer replay of period_search survivors, plus a scalar differential test.

The output includes a short private-prime obstruction for every retained
adjacent pair. Primality uses recursion on complete factorizations of p-1.
"""
import argparse
import json
from pathlib import Path
from math import gcd,isqrt
from functools import lru_cache
from period_search import summarize,sha,Library,lower_priority,HERE
from pell_audit import reference,primes

M=2**319
EXTRA=(665857,1039681,1356850829,167216452795056449,126001,6170921,
       3240904363,1133590139599,7642724235356113)
SMALL=primes(100000)


@lru_cache(None)
def prime(n):
    assert n>=2
    if n==2:return True
    assert n%2
    m=n-1
    factors=[]
    p=2
    while p*p<=m:
        assert p<=10000000,('factoring too slow',n)
        if m%p==0:
            factors.append(p)
            while m%p==0:m//=p
        p+=1 if p==2 else 2
    if m>1:factors.append(m)
    assert all(prime(r) for r in factors)
    for g in range(2,min(n,1000)):
        if pow(g,n-1,n)==1 and all(gcd(pow(g,(n-1)//r,n)-1,n)==1 for r in factors):
            return True
    raise ArithmeticError(('no witness',n))


def defect(n,more=()):
    for ps in (SMALL,EXTRA,more):
        for p in ps:
            if n%p==0 and n%p**2:
                assert prime(p)
                return ['n',p,n%p**2]
            if (n+1)%p==0 and (n+1)%p**3:
                assert prime(p)
                return ['m',p,(n+1)%p**3]
    raise ArithmeticError(('no defect found',n))


def inspect(d,k,J,more=()):
    k0,x,y=reference(d)
    assert k0==k and d//gcd(y,d)==J
    X,Y=1,0
    z=[]
    for j in range(1,321):
        X,Y=x*X+d*y*Y,x*Y+y*X
        if X>=2*M:break
        assert X**2-d*Y**2==1 and (Y%d==0)==(j%J==0)
        if j%J==0 and X%2:
            assert Y%2==0
            n=X//2
            assert n*(n+1)==d*(Y//2)**2
            z.append([d,j,n,*defect(n,more)])
    assert X>=2*M
    return z


def check_prefix(lib,st):
    # Compare with an independent routine with no palindrome stopping rule.
    sf=bytearray([1])*(st+1)
    for j in range(2,isqrt(st)+1):
        sf[j*j::j*j]=bytes(st//(j*j))
    cnt=cut=0
    for d in range(2,st+1):
        if sf[d]:
            k,x,y=reference(d)
            per,steps,J,v=lib.check(d)
            assert (per,steps)==(k,k//2) or per==0 and steps<k//2
            if per:
                assert J==d//gcd(y,d) and gcd(v,d)==gcd(y,d)
            else:
                assert x>=2*M
                cut+=1
            cnt+=1
    return dict(last=st,entries=cnt,long=cut)


def main(a):
    lower_priority()
    out=json.loads(a.report.read_bytes())
    head=out['header']
    assert sha(HERE/'period.c')==head['C'] and sha(HERE/'period_search.py')==head['py']
    journal=a.report.with_suffix('.jsonl')
    with journal.open('rb') as f:
        assert json.loads(next(f))==head
        rows=[json.loads(line) for line in f]
    assert out==summarize(head,rows,sha(journal))
    prefix=None
    if a.lib:
        lib=Library(a.lib)
        prefix=check_prefix(lib,a.prefix)
        for i,row in enumerate(rows):
            if i%1000==0 or i+1==len(rows):
                assert lib.part(row[:2],False)==row
    test=[]
    for d,k,J in out['retained']:
        test.extend(inspect(d,k,J,a.more))
    rec=dict(range=[head['first'],head['last']],height=M,report=sha(a.report),
             auditor=sha(Path(__file__)),ref=sha(HERE/'pell_audit.py'),
             prefix=prefix,total=out['stats']['squarefree'],retained=len(out['retained']),
             checked=len(test),large_divisors=sum(t[4]>100000 for t in test))
    print(rec)
    rec.update(defects=test)
    if a.save:
        a.save.write_text(json.dumps(rec,indent=2)+'\n',encoding='ascii',newline='\n')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions are required')
    cli=argparse.ArgumentParser()
    cli.add_argument('--report',type=Path,required=True)
    cli.add_argument('--lib',type=Path)
    cli.add_argument('--prefix',type=int,default=100001)
    cli.add_argument('--more',type=int,nargs='*',default=[])
    cli.add_argument('--save',type=Path)
    main(cli.parse_args())

