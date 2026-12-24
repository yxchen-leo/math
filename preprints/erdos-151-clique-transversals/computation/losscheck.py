"""Finite part of the equality-case discharging argument.
Enumerates all shapes needed for ten-vertex links. Standard Python only.
All indexing is 0-based. No graph database or isomorphism code is needed.
"""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def bits(n):
    while n:
        a=n&-n
        yield a.bit_length()-1
        n^=a

def low_sides(a):
    pairs=list(combinations(range(a),2))
    for mask in range(1<<len(pairs)):
        if mask.bit_count()<2:
            continue
        Y=[0]*a
        for e in bits(mask):
            i,j=pairs[e]
            Y[i]|=1<<j
            Y[j]|=1<<i
        # Order the small side by its internal degrees. All ties allowed.
        if any(Y[i].bit_count()>Y[i+1].bit_count() for i in range(a-1)):continue
        if any(Y[i]&Y[j] for i in range(a) for j in bits(Y[i])):continue
        yield Y,mask.bit_count()

def profiles(n,number,d):
    a=n-1-d
    for Y,e in low_sides(a):
        P=[m for m in range(1,1<<a) if m.bit_count()<d and
           all(not m&Y[i] for i in bits(m))]
        for B in combinations_with_replacement(P,d):
            if sum(x.bit_count() for x in B)+e+d!=number:continue
            H=[Y[i]+sum((p>>i&1)<<(a+j) for j,p in enumerate(B)) for i in range(a)]
            if min(map(int.bit_count,H))<2 or max(map(int.bit_count,H))>d:continue
            G=H+[p+(1<<(n-1)) for p in B]+[((1<<d)-1)<<a]
            yield G

def cuts(G):
    n=len(G)
    edges=[(i,j) for i in range(n) for j in bits(G[i]) if i<j]
    for s in range(1<<(n-1)):
        k=0
        for i,j in edges:
            if (s>>i^s>>j)&1==0:
                k+=1
                if k==2:break
        if k<=1:return False
    return True

def check(G):
    n=len(G)
    deg=[d.bit_count() for d in G]
    minphi=[3]*n
    # lambda = 3|X|-2e(X) for every nonempty induced subset
    delta=[0]*(1<<n)
    for m in range(1,1<<n):
        x=(m&-m).bit_length()-1
        smaller=m^(1<<x)
        q=delta[smaller]+3-2*(smaller&G[x]).bit_count()
        assert q>=0,(G,m,q)
        delta[m]=q
        if q>=3:continue
        for y in bits((1<<n)-1-m):
            if q<minphi[y]:minphi[y]=q
    loss=sum(3-q for i,q in enumerate(minphi) if deg[i]>=3)
    assert all(q>=1 or deg[i]==2 for i,q in enumerate(minphi))
    assert loss<=4,(G,minphi,loss)
    return loss

def main():
    assert __debug__
    total=Counter()
    for d in range(4,7):
        raw=Counter()
        for G in profiles(10,15,d):
            raw['candidates']+=1
            if not cuts(G):continue
            raw['retained']+=1
            total[check(G)]+=1
        print('degree',d,dict(raw),flush=True)
    print('loss distribution with repetitions',sorted(total.items()))
if __name__=='__main__':main()
