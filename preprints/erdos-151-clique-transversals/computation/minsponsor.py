from satstar import *
from relay import profile_table
def abstract(sig):
    return frozenset(m for m,c in enumerate(sig) if c==0),frozenset(bits(sig[-1]))
@cache
def traitsH(n,d,h):
    return prune(abstract(u) for u in profile_table(n,d,(h,)).get(None,()))
@cache
def selections(n,D,limit=9):
    opts=[]
    d=D.bit_count()
    for k in range(8,limit+1):
        if k<4+d or k==n==4+d:continue
        if k<10:
            P=traitsH(n,d,k)
        else:P=[(frozenset(i for i in range(1<<d)if i.bit_count()<=k-8),frozenset([0]))]
        for B,J in P:
            opts.append((k-8,frozenset(cast(m,D) for m in B),frozenset(cast(y,D) for y in J)))
    return opts

def budget(R,w,cap):
    # counter at least k units at each step
    if cap<0:R.clauses.append([]);return
    prev={}
    for j,values in enumerate(w):
        q={d:R.index+d for d in range(1,cap+1)}
        R.index+=cap
        for cost in set(values):
            S=[a for u,a in zip(values,R.ids[j]) if u>=cost]
            if cost:
                R.index+=1
                f=R.index
                for z in S:R.clauses.append([-z,f])
            for m in range(cap+1):
                if m not in prev and m:continue
                if cost+m==0:continue
                A=([-f]if cost else [])+([-prev[m]]if m else [])
                if cost+m<=cap:A.append(q[cost+m])
                R.clauses.append(A)
        prev=q

def minimum(a,limit=9,bounds=(0,12)):
    g=all_links()[a]
    T=[selections(len(g),x,limit)for x in g]
    if not all(T):return 99,[]
    W=[[k for k,b,j in C]for C in T]
    R=Reject(g,[[(b,j)for k,b,j in C]for C in T])
    lo,hi=bounds
    log=[]
    while lo<=hi:
        p=(lo+hi)//2
        n=len(R.clauses);old=R.index
        budget(R,W,p)
        k=len(R.clauses)
        res=R.solve(allseeds=False,maxit=1500)
        R.index=old
        del R.clauses[n:k]
        if res[0] is None:return None,log+[res]
        if res[0]:
            lo=p+1
            log.append((p,res[1],res[-1]))
        else:
            cost=sum(w[i] for w,i in zip(W,R.witness))
            log.append((p,res[1],res[-1],cost))
            hi=cost-1
    return lo,log
if __name__=='__main__':
    import sys
    L=all_links()
    for a in [6,3,4,63,66,67,840,870,900,916,931]:
        for limit in [9,10]:
            s=minimum(a,limit,(0,min(12,len(L[a])*(limit-8))))
            print(a,limit,sum(degree(L[a])),s,flush=True)
