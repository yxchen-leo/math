"""Cross-checks for hybrid.c (integer reference code and known witnesses)."""
from search import Engine, words, totals, iroot, plan, validate, digest
from concurrent.futures import ThreadPoolExecutor
from random import Random
from math import gcd, isqrt, prod
import argparse
import json
from pathlib import Path
import time


def primes(top):
    table = bytearray([1]) * (top+1)
    for i in range(2,isqrt(top)+1):
        if table[i]:
            table[i*i::i] = bytes((top-i*i)//i+1)
    return [i for i in range(2,top+1) if table[i]]


def small_factor(n, ps):
    f = {}
    for p in ps:
        if n == 1:
            break
        if n%p == 0:
            f[p] = 0
            while n%p==0:
                f[p]+=1
                n//=p
    return n,f


def sample_checks(lib, repetitions, seed):
    rnd = Random(seed)
    x = lib.hi+1
    y = lib.y
    pl = primes(100000)
    ps = [p for p in pl if p<=y]
    assert len(ps)==lib.sizes[2]
    yplus = min(p for p in pl if p>y)
    cap = iroot(x//(yplus**2),3)
    assert cap>y and cap<10**10
    def prime_at_most(t):
        t -= int(t%2==0)
        while t>2:
            if all(t%p for p in pl if p*p<=t):
                return t
            t-=2
        return 2
    biggest = prime_at_most(cap)
    assert biggest>y
    counts = [0]*5

    def check(n, good, rough_expected=None):
        assert 0<n<=x
        a=lib.check(n)
        assert a[0]==good,(n,a,good)
        if rough_expected is not None:
            assert a[1]==rough_expected
        if good:
            counts[0]+=1
            counts[1]+=a[2]
            counts[2]+=a[3]
            counts[3]+=a[4]
        else:
            counts[4]+=1
        w=words(n|1)
        assert lib.lib.fast_signature(*w)==lib.lib.slow_signature(*w)

    # Exact cases across all equality boundaries.
    for n in range(1,30000):
        r,f=small_factor(n,ps)
        if r!=1:
            assert y*y>30000
            f[r]=1
        ok = min(f.values(),default=2)>=2
        check(n,ok)
    for j in range(1,x.bit_length()):
        check(1<<j,j>=2)
    check(biggest**3*yplus**2,True,biggest**3*yplus**2)
    check(yplus**5,True,yplus**5)
    for e in (2,3):
        t=iroot(x,e)
        check(t**e, True)
        check((t-1)**e, True)
    # Positive and negative composites with prescribed exponents, including
    # collisions inside a hash bucket and rough square/cube/mixed cases.
    for i in range(repetitions):
        p=prime_at_most(rnd.randrange(yplus,cap+1))
        q=prime_at_most(rnd.randrange(yplus,min(10**10-1,isqrt(x//p**3))+1))
        assert p>y and q>y
        z=p**3*q**2
        check(z,True,z)
        if p!=q:
            check(p*q**2,False,p*q**2)
            check(p**3*q,False,p**3*q)
        check(p**2,True,p**2)
        check(p**3,True,p**3)
        k=rnd.randrange(1,isqrt(x//z)+1)
        check(z*k*k,True)
        small=rnd.choice(ps)
        if z*small<=x:
            check(z*small,False,0)
        a=rnd.randrange(1,iroot(x,3)+1)
        b=rnd.randrange(1,isqrt(x//a**3)+1)
        check(a**3*b*b,True)
        # A prime above the threshold remains as a singleton.
        r=rnd.randrange(1,isqrt(x//p)+1)
        if r%p:
            check(r*r*p,False)
    return dict(counts=counts,seed=seed,repetitions=repetitions,largest_test_prime=biggest)


def box_checks(lib):
    X=lib.hi
    boxes=[]
    for b,d in [(1,1),(2,1),(3,2),(13,3),(19,11),(35,23),(77,26),
                (101,111),(2,67),(89,22),(203,41),(390,113)]:
        a=iroot(X//(b**4*d**5),3)
        if not a:
            continue
        length=65537 if b<4 else min(5000,a)
        boxes.append((d,d,b,b,max(1,a-length+1),a))
    for step in (0,1,17,65535,65536,65537,123456789):
        boxes.append((1,1,2,2,step+1,step+8193))

    def single(box):
        ans=[]
        for s in (0,1):
            ref=[]
            for cut in (0,2**32-1):
                v,h=lib.scan(box,plus=s,cut=cut,audit=True)
                ref.append((v[:14]+v[15:],h))
            assert ref[0]==ref[1]
            ans.append(ref[0])
        return ans
    with ThreadPoolExecutor(3) as pool:
        parts=list(pool.map(single,boxes))
    return dict(boxes=len(parts), inputs=sum(x[0][0] for a in parts for x in a),
                stripped=sum(x[0][3] for a in parts for x in a))


def independent(lib, upper=10**11):
    # Construct every cube-full integer by adjoining a prime to the
    # exact desired exponent. Independent of the (3,4,5) decomposition.
    ps=primes(iroot(upper,3)+10)
    def dfs(i, n):
        yield n
        for j in range(i,len(ps)):
            p=ps[j]
            v=n*p**3
            if v>upper:
                break
            while v<=upper:
                yield from dfs(j+1,v)
                v*=p
    cube=sorted(dfs(0,1))
    assert len(cube)==len(set(cube))
    # Exact characterization by the full set of a^2*b^3, a,b >= 1.
    powerful={a*a*b**3 for b in range(1,iroot(upper+1,3)+1)
              for a in range(1,isqrt((upper+1)//b**3)+1)}
    cases=[]
    for s in (0,1):
        found=[m for m in cube if m+2*s-1 in powerful]
        box=(1,iroot(upper,5),1,iroot(upper,4),1,iroot(upper,3))
        v,h=lib.scan(box,hi=upper,plus=s,cut=256,audit=True)
        assert v[0]==len(cube)
        assert sorted(x[3] for x in h)==found
        cases.append(found)
    return dict(upper=upper,cubefull=len(cube),powerful_to_upper_plus_one=len(powerful),
                answers_minus_plus=cases)


def smoke(lib,k):
    hi=10**k
    boxes=list(plan(hi))
    validate(boxes, hi)
    out=[]
    for sign in (0,1):
        rows=[[b,*lib.scan(b,hi=hi,plus=sign,cut=1200)] for b in boxes]
        ans=totals(rows)
        assert [r[3] for r in ans['witnesses']]==([8,12167] if sign else [])
        out.append(ans)
    return dict(hi=hi,results=out)


if __name__=='__main__':
    assert __debug__
    ap=argparse.ArgumentParser()
    ap.add_argument('--lib',type=Path,required=True)
    ap.add_argument('--power',type=int,default=34)
    ap.add_argument('--y',type=int,default=19000)
    ap.add_argument('--repeat',type=int,default=1000)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--small',type=int,default=20)
    args=ap.parse_args()
    start=time.monotonic()
    engine=Engine(args.lib,10**args.power,args.y)
    result=dict(hi=engine.hi,y=engine.y,sizes=engine.sizes,library=digest(args.lib))
    print('initialized',result,round(time.monotonic()-start,2),flush=True)
    result['constructed']=sample_checks(engine,args.repeat,366)
    print('constructed',result['constructed'],round(time.monotonic()-start,2),flush=True)
    result['box']=box_checks(engine)
    print('box',result['box'],round(time.monotonic()-start,2),flush=True)
    result['independent']=independent(engine)
    print('independent',result['independent'],round(time.monotonic()-start,2),flush=True)
    result['smoke']=smoke(engine,args.small)
    print('smoke',result['smoke'],round(time.monotonic()-start,2),flush=True)
    args.out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')

