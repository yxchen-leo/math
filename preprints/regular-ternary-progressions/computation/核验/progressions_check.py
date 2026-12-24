"""Second check of the progression theorem. No imports from the first program.
Reduce the coefficients separately to divisors of 100800. Construct the allowed
substitutions by enumerating square divisors. Test local square classes via
cyclic convolution at prime powers, without a minimum-order computation.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt,prod
from pathlib import Path
import json


def table():
    data = []
    def put(*a):
        data.append(tuple(sorted(a)))
    for n in 1,2,3,4,5,8:
        put(1,n,n*n)
    for n in 2,3,4,5,6,8,9,12,16,21,24:
        put(1,1,n)
        put(1,n,n)
    for n in 3,5:
        put(1,2,n)
        put(2,n,2*n)
    for n in 6,8,10,16:
        put(1,2,n)
        put(1,n//2,n)
    for n in 4,10:
        put(1,3,n)
        put(3,n,3*n)
    for n in 12,18,30,36:
        put(1,3,n)
        put(1,n//3,n)
    for n in 12,21,24:
        put(1,9,n)
        put(3,n//3,n*3)
    for n in 4,7,8:
        put(3,3,n)
        put(3,n,n)
    data += [(1,4,6),(2,3,12),(1,4,24),(1,6,24),(1,5,8),(5,8,40),
             (1,5,40),(1,8,40),(1,6,9),(2,3,18),(1,6,16),(3,8,48),
             (1,16,24),(2,3,48),(2,2,3),(2,3,3),(2,3,8),(3,8,12),
             (2,3,9),(2,6,9),(2,5,6),(5,6,15),(2,5,15),(2,6,15),
             (1,2,32),(1,4,36),(1,8,24),(1,8,32),(1,16,48),
             (1,24,72),(1,40,120),(1,48,144),(3,8,24),(3,16,48),
             (3,40,120),(5,8,24),(8,9,24),(8,15,24)]
    assert len(set(data))==len(data)==102
    assert all(a<=b<=c and all(100800%x==0 for x in (a,b,c))for a,b,c in data)
    return data


P=(2,3,5,7)
B=(6,2,2,1)
E=(3,1,1,1)
T=prod(p**b for p,b in zip(P,B))
assert T==100800


@lru_cache(None)
def vectors(n):
    res=[]
    for j in range(1,isqrt(n)+1):
        y=n//(j*j)
        if y*j*j==n and T%y==0:
            res.append(y)
    return res


@lru_cache(None)
def reach(g,p,b,e):
    mod=p**(b+2*e+1)
    mask=(1<<mod)-1
    bits=1
    for c in g:
        grown=0
        for n in set((i*i*c)%mod for i in range(mod)):
            grown |= bits<<n
        bits=(grown&mask)|(grown>>mod)
    return bits


@lru_cache(None)
def tests(g,h,p,b,e):
    m=p**e
    v=0
    while h%p==0:
        h//=p
        v+=1
    assert v<=b
    inv=pow(h,-1,m)
    possible=reach(g,p,b,e)
    out=0
    for order in range(v,2*b+e+2):
        a=order-v
        while a>=b+e+2:
            a-=2
        for u in range(m):
            if u%p==0:continue
            target=(u*inv % m)*(p**a)
            if (possible>>target)&1:
                out|=1<<(m*order+u)
    return out


def candidates():
    count=0
    index={}
    pools={}
    for h in range(1,T+1):
        if T%h:continue
        for g in table_cached:
            row=tuple(tests(g,h,p,b,e)for p,b,e in zip(P,B,E))
            assert all(row)
            idx=index.setdefault(row,len(index))
            for triple in product(*(vectors(h*c) for c in g)):
                count+=1
                f=tuple(sorted(triple))
                pools.setdefault(f,set()).add(idx)
    return list(index),pools,count


def frontier(words,group):
    def size(i):
        return prod(x.bit_count() for x in words[i])
    win=[]
    for i in sorted(group,key=size,reverse=True):
        if not any(all((v & w)==v for v,w in zip(words[i],words[j]))for j in win):
            win.append(i)
    return tuple(sorted(win))


def ball_masks(p,b,e):
    last=2*b+e+1
    m=p**e
    for k in range(last+1):
        # Nonzero residue: all refinements fixing more unit digits
        # correspond to one of the terminal singleton masks.
        for d in range(1,e+1):
            for r in range(1,p**d):
                if r%p:
                    yield sum(1<<(k*m+u)for u in range(r,m,p**d))
        # A ball around zero. Zero belongs to all images.
        if k<last:
            yield sum(1<<(t*m+u)for t in range(k,last+1)for u in range(m) if u%p)


@lru_cache(None)
def outcomes(i,vec):
    all_set=(1<<len(vec))-1
    answer={((all_set,),all_set)}
    for block in all_blocks[i]:
        # Construct inclusion-minimal masks of available witnesses.
        vals=[all_set]
        while block:
            pos=block&-block
            block^=pos
            w=sum(1<<t for t,x in enumerate(vec)if x&pos)
            if not w:
                vals=[]
                break
            if all(s&w!=s for s in vals):
                vals=[s for s in vals if s&w!=w]
                vals.append(w)
        if vals:
            cap=all_set
            for x in vals:cap &= x
            answer.add((tuple(sorted(vals)),cap))
    return answer


def verify(series):
    slots=[outcomes(i,tuple(w[i]for w in series))for i in range(4)]
    n=0
    for (aa,a),(bb,b),(cc,c),(dd,d) in product(*slots):
        n+=1
        if a&b&c&d:continue
        assert any((r&s&t&u)==0 for r,s,t,u in product(aa,bb,cc,dd))
    return n


table_cached=table()
all_blocks=[tuple(ball_masks(p,b,e))for p,b,e in zip(P,B,E)]


def run():
    words,pools,subs=candidates()
    print('Ordered substitutions',subs,'systems',len(pools),'profiles',len(words),flush=True)
    stats=Counter()
    by_key={}
    for f,group in pools.items():
        key=frontier(words,group)
        stats[len(key)]+=1
        by_key.setdefault(key,f)
    print('Essential systems',len(by_key),dict(stats),flush=True)
    assert stats and min(stats)==1 and max(stats)==3
    tested=0
    for key in by_key:
        tested+=verify([words[i] for i in key])
    data=dict(table=len(table_cached),modulus=T,substitutions=subs,
              f_triples=len(pools),profiles=len(words),essential_patterns=len(by_key),
              multiplicities=dict(sorted(stats.items())),mask_tuples=tested)
    print(data,flush=True)
    return data


if __name__=='__main__':
    if not __debug__:raise ValueError('Run with assertions enabled')
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path)
    ns=parser.parse_args()
    data=run()
    if ns.out:
        ns.out.write_bytes((json.dumps(data,indent=2)+'\n').encode('ascii'))
