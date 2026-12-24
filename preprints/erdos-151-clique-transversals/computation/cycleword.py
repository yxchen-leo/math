"""Arc consistency on all subsets of a link."""
from rimkernel import *
from stars import classes
from collections import deque

def close(g,w,upto=12,rule=rule,full=False):
    e=len(edges(g));size=len(g)
    A=[word(e)]*(1<<size)
    A[0]=bad(g)
    Q=deque([0])
    here={0}
    while Q:
        S=Q.popleft();here.remove(S)
        if not A[S]:return S+1 if not full else A
        for x in bits(S):
            T=S^(1<<x)
            if A[T]&~A[S]:
                A[T]&=A[S]
                if T not in here:Q.append(T);here.add(T)
        if S.bit_count()>=upto:continue
        for x in bits((1<<size)-1-S):
            n=7+w[x]-(g[x]&S).bit_count()
            if n>7:continue
            L=positions(g,x,g[x]&~S)
            if not L:val=A[S]
            else:val=update(e,A[S],L,rule(n,len(L)))
            T=S|(1<<x)
            if A[T]&~val:
                A[T]&=val
                if T not in here:Q.append(T);here.add(T)
    return 0 if not full else A

def profile(n,t,k,upto=12):
    total=0;passed=0
    for a,g in enumerate(classes(n)):
        if sum(map(int.bit_count,g))!=t:continue
        examples=[]
        for w in weights(n,k):
            if any(z.bit_count()>h+4 for z,h in zip(g,w)):continue
            total+=1
            s,T=solve(g,w,upto=min(5,upto),feedback=True)
            if s:continue
            if not close(g,w,upto):examples.append(w)
        if examples: print(a,len(examples),examples[:3],flush=True)
        passed+=len(examples)
    print(n,t,k,passed,'/',total,flush=True)
if __name__=='__main__':
    import sys
    profile(*map(int,sys.argv[1:]))
