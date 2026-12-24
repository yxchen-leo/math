"""Strict local triangle inequality for a critical K4-free graph of degree <= 11.
Use Python >= 3.10. The only local imports are losscheck.py and links.py.
There are no external tables, solvers, or floating-point calculations.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from functools import cache
from links import bits,canonical
from losscheck import profiles,cuts

@cache
def deg(g):
    return tuple(x.bit_count() for x in g)
def generate():
    G=set()
    for n in (8,10):
        for d in range(3,min(n-4,5)+1):
            a=b=0
            for L in profiles(n,3*n//2,d):
                a+=1
                if not cuts(L):continue
                b+=1
                G.add(canonical(L))
            print('generated',n,d,a,b,len(G),flush=True)
    return sorted(G,key=lambda g:(len(g),g))
def phi(g,m):
    return 3*m.bit_count()-sum((g[i]&m).bit_count()for i in bits(m))
@cache
def q(g):
    n=len(g)
    R=[4]*n
    for Y in range(1,1<<n):
        v=phi(g,Y)
        assert v>=0
        if Y.bit_count()<2 or v>=4:continue
        for i in bits(((1<<n)-1)^Y):R[i]=min(R[i],v)
    return tuple(R)
def union(D):
    s=0
    for i,j in D:s|=(1<<i)|(1<<j)
    return s
@cache
def testcuts(g):
    # Any cuts are allowed as necessary tests. It suffices to use those
    # with <=6 defects and at most half the incident edges defective at each point.
    E=[(i,j)for i,N in enumerate(g)for j in bits(N) if i<j]
    result=[]
    for m in range(1<<(len(g)-1)):
        D=tuple((i,j) for i,j in E if ((m>>i)^(m>>j))&1==0)
        assert len(D)>=2
        if len(D)>6:continue
        if any(2*sum(i in e for e in D)>d for i,d in enumerate(deg(g))):continue
        result.append(D)
    return tuple(sorted(result,key=len))
@cache
def tests(g):
    return tuple(tuple((tuple(bits(union(S))),6*(k-1)) for k in range(2,len(D)+1)
                       for S in combinations(D,k)) for D in testcuts(g))
def score_pass(L):
    R=defaultdict(set)
    for g in L:
        for c,a in zip(deg(g),q(g)):R[c].add(a)
    print('ranges',[(c,sorted(R[c]))for c in sorted(R)],flush=True)
    keep=[]
    hist=Counter()
    for g in L:
        t=sum(q(g))
        checks=tests(g)
        N=0
        for p in product(*(sorted(R[d]) for d in deg(g))):
            if sum(p)<t:continue
            hist['tested']+=1
            for check in checks:
                if not any(sum(p[i] for i in W)<=limit for W,limit in check):
                    break
            else:
                hist['passed']+=1
                assert sum(p)==t,(g,q(g),p)
                N+=1
        if N:keep.append(g)
    print('pass',len(L),hist['tested'],hist['passed'],len(keep),flush=True)
    return keep
def last(g):
    # Last three types. For every high location, attaining phi=3
    # after deleting it entails retaining at least three of its neighbors.
    d=deg(g)
    assert all(a==(0 if b==2 else 3) for a,b in zip(q(g),d))
    for i,c in enumerate(d):
        if c<4:continue
        for Y in range(1,1<<len(g)):
            if (Y>>i)&1 or Y.bit_count()<2:continue
            if phi(g,Y)==3:assert (g[i]&Y).bit_count()>=3
    for D in testcuts(g):
        if len(D)!=2 or union(D).bit_count()!=4:continue
        W=union(D)
        if not all(min(d[i],d[j])==2 and max(d[i],d[j])>=4 for i,j in D):continue
        other=sum(1<<i for i,c in enumerate(d) if c>=3 and not W>>i&1)
        if any(d[x]>=4 and (g[x]&~other).bit_count()<=2 for x in bits(W)):
            print('last',g,D,flush=True)
            return
    raise AssertionError(g)
def main():
    if not __debug__:raise RuntimeError('Python assertions must be enabled.')
    G=generate()
    print('eligible',sorted(Counter(map(len,G)).items()),flush=True)
    assert len(G)==249
    R=score_pass(G)
    assert len(R)==7
    T=score_pass(R)
    assert len(T)==3
    for g in T:last(g)
    print('strict local inequality checked')
if __name__=='__main__':main()
