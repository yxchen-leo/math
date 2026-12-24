"""Examine the 73 -> 67 and 66 -> 67 construction routes."""
from pathlib import Path
from functools import cache
from collections import Counter
from time import monotonic
from itertools import combinations
from links import bits
def read(n):
    return [int(x[::-1],2) for x in Path('r%d.txt'%n).read_text().split()]
def level(G,t):
    n=len(G)
    full=(1<<n)-1
    out=[]
    # greedy partition of the candidate set into disjoint edges + singles
    def go(M,k,S):
        if not k:
            out.append(S)
            return
        if M.bit_count()<k:return
        odd=M
        skip=M.bit_count()-k
        while odd and skip>=0:
            a=odd&-odd
            odd^=a
            u=G[a.bit_length()-1]&odd
            if u:
                odd^=u&-u
                skip-=1
        if skip<0:return
        while M.bit_count()>=k:
            a=M&-M;M^=a
            go(M&~G[a.bit_length()-1],k-1,S|a)
    go(full,t,0)
    return out

def investigate(n,t):
    G=read(n);T=monotonic()
    print('graph',n,Counter(x.bit_count() for x in G),flush=True)
    I=level(G,t)
    print('sets',len(I),round(monotonic()-T,2),flush=True)
    cov=[0]*n
    for j,seq in enumerate(I):
        for i in bits(seq):cov[i]|=1<<j
    print('occurrences',Counter(x.bit_count() for x in cov),flush=True)
    if n==73:
        print('first 66 changes',sum((u^(v%2**66)).bit_count() for u,v in zip(read(66),G)),flush=True)
        print('last 7',sum(i<2**66 for i in I),[sum(i<2**66 or (i>>66)==1<<p for i in I) for p in range(7)],flush=True)
    if n==66:
        choices=[x for x in I if not any((G[j]>>i)&1 for i,j in combinations(bits(x),2))]
        F=(1<<len(I))-1
        rem=[]
        for m in choices:
            z=F
            for i in bits(m):z&=~cov[i]
            rem.append(z.bit_count())
        print('13-neighbor extensions leave',min(rem),max(rem),flush=True)
if __name__=='__main__':
    for n,t in [(73,14),(66,13)]:investigate(n,t)
