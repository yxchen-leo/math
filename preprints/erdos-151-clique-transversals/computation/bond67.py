"""Joint projection of two bordering stars after a central deletion."""
import sponsor as sp
from room11 import *
from itertools import permutations
import verify69 as p
@cache
def minimal_set(S):
    Z=[]
    for v in sorted(S,key=int.bit_count):
        if all(w&~v for w in Z):Z.append(v)
    return tuple(Z)
@cache
def star(h,d):
    m=(1<<(1<<d))-1
    R=set()
    for vector in sp.packets(h):
        i=0
        while vector:
            i|=vector&m;vector>>=1<<d
        if i:R.add(i)
    # also reduce to packets that cover a particular entry later
    return frozenset(R)
@cache
def source(n,c,d):
    S=set()
    for g in readlinks(n):
        for i,r in enumerate(g):
            if r.bit_count()!=c:continue
            for j in bits(r):
                if g[j].bit_count()!=d:continue
                O=tuple(bits(universe(g)&~(r|g[j])))
                for A in permutations(bits(g[i]^(1<<j))):
                    for U in permutations(bits(g[j]^(1<<i))):
                        S.add(restrict(g,A+U+O))
    return tuple(S)
@cache
def corpus(n,c,d):
    return set().union(*(star(h,c+d-2)for h in source(n,c,d)))
if __name__=='__main__':
 for n in [8,9]:
    for c in range(2,5):
        for d in range(2,5):
            a=corpus(n,c,d)
            m=minimal_set(frozenset(a))
            print(n,c,d,len(source(n,c,d)),len(a),len(m),Counter(x.bit_count()for x in m),flush=True)
