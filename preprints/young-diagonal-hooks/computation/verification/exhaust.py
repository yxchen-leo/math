"""Check simultaneous balancing against ordinary hook products for small shapes."""
from math import prod, factorial
from collections import Counter
from itertools import combinations
from sys import argv

def parts(n,b):
    if n==0:
        yield ()
    for x in range(min(n,b),0,-1):
        for t in parts(n-x,x):
            yield (x,)+t

def hooks(p):
    col=[sum(x>j for x in p) for j in range(max(p,default=0))]
    a=[v-i-1 for i,v in enumerate(p) if v>i]
    b=[v-j-1 for j,v in enumerate(col) if v>j]
    h=prod(v+col[j]-i-j-1 for i,v in enumerate(p) for j in range(v))
    return a,b,h

def rows(a,b):
    assert len(a)==len(b)
    for seq in (a,b):
        assert all(v>=0 for v in seq)
        assert all(x>y for x,y in zip(seq,seq[1:]))
    v=Counter()
    for i,(x,y) in enumerate(zip(a,b)):
        v[i]+=x+1
        for j in range(i+1,i+y+1):
            v[j]+=1
    return tuple(v[i] for i in range(len(v)))

def check(nmax):
    stats=Counter()
    for n in range(nmax+1):
        best=None
        opt=[]
        for p in parts(n,n):
            a,b,h=hooks(p)
            assert rows(a,b)==p and factorial(n)%h==0
            vp=prod((a[i]-a[j])*(b[i]-b[j]) for i,j in combinations(range(len(a)),2))
            assert vp*h==prod(factorial(x) for x in a+b)*prod(x+y+1 for x in a for y in b)
            u=[(x+y+1)//2 for x,y in zip(a,b)]
            v=[(x+y)//2 for x,y in zip(a,b)]
            oriented=all(y<=x<=y+1 for x,y in zip(a,b))
            flipped=all(x<=y<=x+1 for x,y in zip(a,b))
            z=rows(u,v)
            assert sum(z)==n
            c,d,g=hooks(z)
            assert (u,v)==(c,d)
            assert g<=h and (g==h)==(oriented or flipped)
            # Transfer just on the side where the leg is longer.
            ua=[max(x,z) for x,z in zip(a,u)]
            vb=[min(x,z) for x,z in zip(b,v)]
            oz=rows(ua,vb)
            assert sum(oz)==n
            i,j,og=hooks(oz)
            assert (i,j)==(ua,vb)
            assert og<=h and (og==h)==(flipped or all(x>=y for x,y in zip(a,b)))
            stats['all']+=1
            stats['strict']+=int(g<h)
            stats['one-sided strict']+=int(og<h)
            if best is None or best>h:
                best=h
                opt=[]
            if h==best:
                opt.append(oriented or flipped)
        assert opt and all(opt)
        stats['maximizers']+=len(opt)
    print('PASS all partitions of sizes 0..'+str(nmax))
    print(dict(stats))
    print('Checked coordinates, hook products, simultaneous and one-sided changes, equality and all maxima.')

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(int(argv[1]) if len(argv)>1 else 32)
