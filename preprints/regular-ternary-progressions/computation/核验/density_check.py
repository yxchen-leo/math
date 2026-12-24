"""Independent check by exact rational recursion through congruence classes.
Uses only the second local image program, progressions_check.py."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm,prod
from pathlib import Path
import argparse
import json
from progressions_check import table_cached,candidates,frontier,P,B,E


def signature(f):
    x=[]
    for i in range(3):
        a=f[i-1]*f[i]
        for p in P:
            while a%(p*p)==0:
                a//=p*p
        x.append(a)
    return tuple(sorted(x))


def weighted(a,b,r,s):
    return tuple((r*x+s*y)/Fraction(r+s) for x,y in zip(a,b))


@lru_cache(None)
def distributions(index,words):
    p=P[index]
    precision=E[index]
    step=p**precision
    size=1<<len(words)
    end=2*B[index]+precision
    possible={}
    full=[]
    def vector(labels):
        return tuple(Fraction(labels.count(a),len(labels)) for a in range(size))
    def save(law,conditioned):
        assert all(x>=0 for x in law) and sum(law)==1
        possible[law]=min(conditioned,possible.get(law,p))
    for i in range(end+2):
        sign={a:sum(1<<j for j,w in enumerate(words) if w>>(step*i+a)&1)
              for a in range(step) if a%p}
        full.append(vector(list(sign.values())))
        for cut in range(1,precision+1):
            for init in range(p**cut):
                if init%p:
                    save(vector([s for a,s in sign.items() if a%p**cut==init]),p)
    a=weighted(full[-2],full[-1],p,1)
    b=weighted(full[-1],full[-2],p,1)
    assert a==weighted(full[-2],b,p-1,1) and b==weighted(full[-1],a,p-1,1)
    save(a,p)
    save(b,p)
    for i in range(end-1,-1,-1):
        a=weighted(full[i],a,p-1,1)
        save(a,p if i else 1)
    return tuple(possible.items())


@lru_cache(None)
def union(laws):
    support={len(laws[0])-1:Fraction(1)}
    for law in laws:
        joined=Counter()
        for i,x in support.items():
            for j,y in enumerate(law):
                if y:
                    joined[i&j]+=x*y
        support=joined
    assert sum(support.values())==1
    prob=1-support[0]
    if prob==1:
        assert any(all(t&k for t in support) for k in (1,2,4))
    return prob


def check():
    limits={}
    for g in table_cached:
        sig=signature(g)
        limits[sig]=lcm(*g,limits.get(sig,1))
    words,pools,subs=candidates()
    specs=set()
    seq=[]
    maxima={}
    count=0
    sets=Counter()
    for f,idx in pools.items():
        sig=signature(f)
        if lcm(*f)!=limits[sig]:continue
        frame=frontier(words,idx)
        assert frame and len(frame)<=3
        sets[len(frame)]+=1
        dist=[distributions(j,tuple(words[i][j]for i in frame))for j in range(4)]
        top=Fraction(0)
        for pick in product(*dist):
            laws,primes=zip(*pick)
            prob=union(laws)
            if prob<1:top=max(top,prob)
            count+=1
            specs.add((prob,prod(primes)))
        maxima[sig]=max(maxima.get(sig,0),top)
        seq.append(f)
    valid=sorted({(p,d) for p,d in specs if all(p!=q or d==b or d%b for q,b in specs)})
    assert max(maxima.values())==Fraction(15,16)
    result=dict(ordered_substitutions=subs,normalised_triples=len(seq),counts=dict(sorted(sets.items())),
                tests=count,pairs=len(valid),distinct_densities=len({p for p,d in valid}),
                maximal=[[g,str(p)]for g,p in sorted(maxima.items())],
                spectrum=[[str(p),d]for p,d in valid])
    print({k:v for k,v in result.items()if k!='spectrum'})
    return result


if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path)
    ns=parser.parse_args()
    data=check()
    if ns.out:
        ns.out.write_bytes((json.dumps(data,indent=2)+'\n').encode('ascii'))
