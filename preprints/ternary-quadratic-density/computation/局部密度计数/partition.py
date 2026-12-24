"""Exact rational series for images of quadratic forms over the 2-adic integers.

The forward evaluator is the pairwise tail algorithm of the companion
review package. Gap coverage and conversion to series are proved in README.md.
Use Python 3.10 or later with assertions enabled.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import accumulate, permutations, product
from math import comb
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
                       'ternary-quadratic-density' / 'computations'))
from dyadic import UNITS, table


# normalized lists of rank n=1..4, one representative up to unit scaling
def standard(n,cut=9):
 assert 1<=n<=4 and cut>=9
 for m in range(n//2+1):
    k=n-m
    for planes in set(permutations((1,)*m+(0,)*(k-m))):
        choices=[('E','H') if i else UNITS for i in planes]
        if 0 in planes:choices[planes.index(0)]=(1,)
        for g in product(*choices):
            for gaps in product(range(cut+2),repeat=k-1):
                if any(d==0 and str(y)>str(z) for d,y,z in zip(gaps,g,g[1:])):continue
                a=(0,*accumulate(gaps))
                marks=tuple(x+4 for x,v in zip(a,gaps) if v>=cut)
                yield tuple(zip(g,a)),marks

def coordinates(t,mass):
 if mass:
    h=max(x for x in t if x is not None)
    z=sum(1<<(h-x) for x in t if x is not None)
    return tuple((h-i,1)for i in range(z.bit_length()-1,-1,-1)if z >>i &1)
 d=Counter()
 for i,x in enumerate(t):
    if x is not None:d[x]+=1<<(i%4)
 return tuple(sorted(d.items()))

def encode(coords,marks):
 # The initial gap is the absolute initial position, the others are successive differences
 z=tuple(i for i,x in coords)
 k=tuple(a for _,a in coords)
 assert not marks or z[0]<=marks[0]
 flex=(False,)+tuple(any(u<=pos<v for pos in marks) for u,v in zip(z,z[1:]))
 vec=tuple(x-y for x,y in zip(z,(0,*z)))
 key=(k,tuple(x%2 for x in vec))
 return key,tuple(zip(vec,flex))

def terms(rows,add_shift=False):
    # Union of equalities or tails in step-two coordinates
    if not add_shift:
        yield from rows
        return
    for ((k,p),v) in rows:
        for h in (0,1):
            r=v[0][0]+h
            yield ((k,(r%2,)+p[1:]),((r,True),)+v[1:])

@lru_cache(None)
def disjoint(U):
    # Group simplicial series by (minimal exponent, number of free gaps)
    if not U:return Counter()
    if () in U:return Counter({(0,0):1})
    values=sorted(set(w[0][0] for w in U))
    assert all(v%2==values[0]%2 for v in values)
    top=max(values); res=Counter()
    for x in range(min(values),top+3,2):
        child=frozenset(z[1:] for z in U if z[0][0]==x or (z[0][1] and z[0][0]<=x))
        for (s,r),a in disjoint(child).items():res[s+x,r+(x>top)]+=a
    return res

def count(rows,shift):
    groups=defaultdict(set)
    for k,v in terms(rows,shift):groups[k].add(v)
    result=Counter()
    for U in groups.values():result.update(disjoint(frozenset(U)))
    return result

def numerator(c,n,mass):
    ans=Counter()
    for (a,d),v in c.items():
        assert d<=n
        a+=int(mass)
        for j in range(n-d+1):ans[a+2*j]+=(-1)**j*comb(n-d,j)*v
    # A binary word for 6*d may end at -2 only when 6*d=4.
    # The corresponding height is 0 instead of -1.
    if ans[-1]:
        u=ans[-1]
        for j in range(n+1):
            factor=(-1)**j*comb(n,j)*u
            ans[2*j-1]-=factor;ans[2*j]+=factor
    assert min(t for t in ans if ans[t])>=0
    return [ans[i]for i in range(max(t for t in ans if ans[t])+1)]

def expand(poly,k,M):
    a=list(poly)+[0]*(M+1)
    for _ in range(k):
        for i in range(2,len(a)):a[i]+=a[i-2]
    return a[:M+1]


def run(n):
    rows=defaultdict(set)
    total=0
    for form0,marks in standard(n):
        total+=1
        f=table(form0)
        # Unit scaling preserves the measure but permutes the labels.
        fs={tuple(f[j+(u*g%8)//2] for j in (0,4)for g in UNITS) for u in UNITS}
        for kind,family in (('measure',[f]),('image',fs)):
            for t in family:
                key=encode(coordinates(t,kind=='measure'),marks)
                rows[kind,'all'].add(key)
                if n==3:
                    rows[kind,'anisotropic' if None in t else 'isotropic'].add(key)
    ret={}
    for (kind,group),patt in sorted(rows.items()):
        for shift in (False,True):
            b=count(patt,shift)
            k=n-1+int(shift)
            poly=numerator(b,k,kind=='measure')
            scope='arbitrary' if shift else 'primitive'
            ret[f'{n}/{kind}/{group}/{scope}']={'power':k,'numerator':poly}
    print('gap partition',n,total,'lists',len(ret),'series',flush=True)
    return ret


def main():
    if not __debug__:raise SystemExit('Use Python without -O')
    result={}
    for n in range(1,5):
        result.update(run(n))
    return result


if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,indent=2))
