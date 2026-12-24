"""Explore maximum support degree 9. Frozen exterior spoke constraints."""
from verify68high import *
from pathlib import Path
from collections import defaultdict
import json
from itertools import product
def cm(n):
    res=[tuple(h) for h in json.load(open('links%d.json'%n))]
    return [h for h in res if max(map(int.bit_count,h))<=4]
A8=cm(8)
A9=cm(9)
ALL=A8+A9
def limit(h,i):
    return 1-((blocked(minor(h,1<<i))!=0) if len(h)==9 else 0)
def minor(h,m,order=None):
    if order is None:order=tuple(bits(((1<<len(h))-1)^m))
    return tuple(sum(((h[j]>>t)&1)<<k for k,t in enumerate(order)) for j in order)
@cache
def restricted(h,t):
    n=len(h)
    assert t<=n<=8
    sets={full(n)}
    for i,j in pairs(h):
        sets={s & ~(col(n,i,c)&col(n,j,c)) for s in sets for c in (0,1)}
    return frozenset(project(s,n,range(t,n))&full(t) for s in sets)
@cache
def pack(h,i,t):
    Q=t+tuple(bits(((1<<len(h))-1)^(1<<i)^h[i]))
    return restricted(minor(h,0,Q),len(t))
def small(P):
    return tuple(sorted(s for s in P if s and not any(t and s!=t and t&s==t for t in P)))
@cache
def touch(h,i):
    t=h[i].bit_count()
    W=pack(h,i,tuple(bits(h[i])))
    allp=full(t)
    reduced=small({s for s in W if not s&1 and not s>>(2**t-1)})
    return (int(0 in W),reduced)
@cache
def signature(h):
    return tuple(sorted((e.bit_count(),touch(h,i)[0],tuple(sorted(x.bit_count() for x in touch(h,i)[1]))) for i,e in enumerate(h)))
def explore():
    reps=Counter()
    exact=Counter()
    for h in ALL:
        reps[sum(map(int.bit_count,h))]+=1
        for i,R in enumerate(h):
            t=R.bit_count()
            m,a=touch(h,i)
            exact[t,m,tuple(sorted(z.bit_count() for z in a))]+=1
    print(reps,flush=True)
    print('touch',exact,flush=True)
    for j,h in enumerate(ALL):
        if len(h)==9 and sum(map(int.bit_count,h))<28:continue
        print(j,sum(map(int.bit_count,h)),h,' | ',[(c,b,min(s or [-1])) for c,b,s in signature(h)],flush=True)
if __name__=='__main__':explore()
