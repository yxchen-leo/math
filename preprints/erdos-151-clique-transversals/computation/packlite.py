from packmall import *
import restore
from cleanrestore import trivial
from itertools import combinations_with_replacement

def weaker(g,w,x,T):
    c=g[x].bit_count()
    k=T.bit_count()
    n=7+w[x]+k-c
    if c>w[x]+4:return ()
    if n==7 or not k:return trivial(k)
    if n<=4:return (3,) if k==1 else generic(4,k)
    if n==6 and k==2 and w[x]==0 and low32:
        return (3,5,9,10,12,6)
    if n==5 and k==2 and w[x]==0 and low42:
        return (9,7,14)
    if n==6 and k==3 and w[x]==0 and low43:
        from cleanrestore import anylow
        return anylow(4,3)
    return generic(n,k)

def weights(n,k):
    for arr in combinations_with_replacement(range(n),k):
        yield tuple(arr.count(i) for i in range(n))

def scan9():
    for a,g in enumerate(classes(9)):
        if sum(map(int.bit_count,g))!=28:continue
        ws=[w for w in weights(9,3) if all(u.bit_count()<=4+z for u,z in zip(g,w)) and check(g,w)]
        print(a,len(ws),ws[:1],flush=True)

if __name__=='__main__':
    restore.pack=weaker
    low32=True; low42=True; low43=True
    scan9()

