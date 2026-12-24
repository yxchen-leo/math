from rimkernel import *
from stars import classes

def traceinfo(g,w,t):
    m=[3 for x in g]
    a=[]
    for S,xs in t:
        for x in xs:
            q=(g[x]&S).bit_count()
            k=(g[x]&~S).bit_count()
            n=7+w[x]-q
            r=rule(n,k)
            cap=q-(0 if r==0 else 1 if r==2 else 4-min(k,3))
            m[x]=min(cap,m[x])
            a.append((S,x,r))
    return tuple(m),tuple(a)

def prune(g):
    W=[w for w in weights(len(g),3) if all(d.bit_count()<=k+4 for d,k in zip(g,w))]
    choices={}
    for w in W:
        size,t=solve(g,w,upto=6)
        assert size
        m,a=traceinfo(g,w,t)
        assert all(x<=y for x,y in zip(w,m))
        if m not in choices or len(a)<len(choices[m]):choices[m]=a
    remain=set(range(len(W)))
    sets={m:{i for i,w in enumerate(W) if all(x<=y for x,y in zip(w,m))} for m in choices}
    picks=[]
    while remain:
        m=max(sets,key=lambda m:len(sets[m]&remain)/len(choices[m]))
        remain-=sets[m]
        picks.append((m,choices[m]))
    final=[]
    for m,a in reversed(picks):
        if not sets[m]<=remain:
            final.append((m,a))
            remain|=sets[m]
    return final

if __name__=='__main__':
    count=0
    for i,g in enumerate(classes(9)):
        if sum(map(int.bit_count,g))!=28:continue
        picks=prune(g)
        print(i,len(picks),sum(len(t) for m,t in picks),max(len(t) for m,t in picks),flush=True)
        count+=sum(len(t) for m,t in picks)
    print('total',count)

