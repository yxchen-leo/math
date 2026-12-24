"""Reconstruct images by cyclic convolution of actual block values.

This test does not call the threshold recurrence until comparing the answer.
The mixed terms of a plane are evaluated by grouping coordinates by their
common power of two and using an odd coordinate as the scale.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as combos,product
import json
from pathlib import Path
from random import Random

import dyadic as d


@lru_cache(16000)
def squares_mask(g,a,bits):
    if a>=bits:return 1
    m=1<<(bits-a)
    if g=='H':
        residues=set(range(m))
    elif g=='E':
        units={i*i%m for i in range(1,m,2)}
        r0={(1+y+y*y)%m for y in range(m)}
        # Symmetry interchanges the odd coordinate and the other one.
        both={(c*y)%m for c in units for y in r0}
        residues={0}
        for k in range(0,bits-a,2):
            residues.update((r<<k)%m for r in both)
    else:
        residues={g*i*i % m for i in range(m)}
    return sum(1<<(r<<a) for r in residues)


def ones(x):
    while x:
        lo=x & -x
        yield lo.bit_length()-1
        x-=lo


def conv(x,y,bits):
    m=1<<bits
    if x.bit_count()>y.bit_count():x,y=y,x
    ans=0
    for index in ones(x):ans |= y<<index
    return ans&((1<<m)-1) | (ans>>m)


def raw(f,bits):
    mask=1
    for g,a in f:mask=conv(mask,squares_mask(g,a,bits),bits)
    return mask


@lru_cache(10000)
def extract(mask,bits):
    t=[]
    for parity in (0,1):
        for u in (1,3,5,7):
            t.append(next((v for v in range(parity,bits-2,2)
                           if mask>>(u<<v)&1),None))
    return tuple(t)


def forms(n,limit,primitive=True):
    gs=[(g,a)for a in range(limit+1)for g in (1,3,5,7)]
    ps=[(g,a)for a in range(limit+1)for g in ('H','E')]
    for k in range(n//2+1):
        for s in combos(gs,n-2*k):
            for z in combos(ps,k):
                f=tuple(sorted(s+z,key=lambda p:p[1]))
                if not primitive or f[0][1]==0:yield f


def leading():
    pairs=Counter()
    sq={i*i%16 for i in range(16)}
    for v,w in product(range(16),repeat=2):
        s={(x+v*y+w*z)%16 for x,y,z in product(sq,repeat=3)}
        a=sum(i in s for i in (1,3,5,7))
        b=sum(i in s for i in (2,6,10,14))
        pairs[a,b]+=1
    for f in (lambda x,y:x*y,lambda x,y:x*x+x*y+y*y):
        plane={f(x,y)%16 for x,y in product(range(16),repeat=2)}
        for v in range(16):
            s={(x+v*y)%16 for x,y in product(sq,plane)}
            a=sum(i in s for i in (1,3,5,7))
            b=sum(i in s for i in (2,6,10,14))
            pairs[a,b]+=1
    assert sum(pairs.values())==288
    assert set(pairs)=={(1,0),(2,0),(2,2),(2,4),(3,4),(4,0),(4,3),(4,4)}
    return {str(k):v for k,v in sorted(pairs.items())}


def compare(limit=3):
    data={}
    for n in range(1,5):
        seen=set()
        count=0
        bits=limit+7
        for f in forms(n,limit):
            count+=1
            x=raw(f,bits)
            a=extract(x,bits)
            b=d.table(f)
            assert a==b and d.valid(a),(n,f,a,b)
            if n==4:
                # Check invariance under all translations in 2^a Z_2.
                m=1<<f[-1][1]
                base=x&((1<<m)-1)
                assert base*((1<<(1<<bits))-1)//((1<<m)-1)==x
            if a not in seen:
                seen.add(a)
                w=d.inverse(a,n)
                assert w and d.table(w)==a
        data[n]={'forms':count,'tables':len(seen)}
        print('compared',n,data[n],flush=True)
    return data


def rank_four():
    total=0
    for f in forms(4,1):
        total+=1
        vals=set(ones(raw(f,4)))
        assert all(u in vals for u in range(1,16,2))
        if f[-1][1]==0:
            assert vals==set(range(16))
    t=(0,0,2,2,1,1,1,1)
    assert d.table(((1,0),(1,1),('H',3)))==t
    assert d.inverse(t,3) is None and d.inverse(t,4)
    return total


def inverse_tests():
    # The binary value 2/3 contrasts with the ternary exclusion.
    data={}
    for n,r in [(2,'2/3'),(3,'2/3'),(3,'5/6'),(3,'15/16'),(4,'5/6'),
                (4,'3/4'),(100,'7/8'),(3,'2/5')]:
        witness=d.density_inverse(Q(r),n)
        assert bool(witness)==((n,r) not in {(3,'2/3'),(4,'5/6'),(3,'2/5')})
        if witness:
            t,s=witness
            assert d.density(t)==Q(r) and d.table(s)==t
        data[str(n)+' / '+r]=witness
    return data


def sparse(reps):
    rnd=Random(463906)
    m=0
    for _ in range(reps):
        n=rnd.randint(1,8)
        avail=n
        f=[]
        while avail:
            options=[g for g in d.COST if d.COST[g]<=avail]
            g=rnd.choice(options)
            a=rnd.choice((0,1,2,5,10**12,10**30))+rnd.randrange(5)
            avail-=d.COST[g]
            f.append((g,a))
        t=d.table(f)
        assert d.table(reversed(f))==t
        f.sort(key=lambda x:x[1])
        if n>=4:
            core=[]
            left=4
            for g,a in f:
                if left==0:break
                if d.COST[g]>left:g=1
                core.append((g,a))
                left-=d.COST[g]
            assert d.table(core)==t
        if _<50:
            q=d.inverse(t,n)
            assert q and d.table(q)==t
            m+=1
    return {'seed':463906,'forward_and_truncation':reps,'inverse':m}


def main():
    assert __debug__
    p=ArgumentParser()
    p.add_argument('--out',type=Path)
    p.add_argument('--limit',default=3,type=int,choices=range(1,6))
    ns=p.parse_args()
    results={'leading_rows':leading(),'normalized_rank_four':rank_four(),'block_exponent_limit':ns.limit,
             'raw':compare(ns.limit),'density_inverse':inverse_tests(),'sparse':sparse(5000)}
    print('PASS',results['leading_rows'],results['normalized_rank_four'],results['sparse'])
    if ns.out:ns.out.write_bytes((json.dumps(results,indent=2)+'\n').encode('ascii'))


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions must be enabled')
    main()
