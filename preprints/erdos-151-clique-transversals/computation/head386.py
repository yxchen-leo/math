from row386 import *
@cache
def coltab(g,k,e):
    initrow(g)
    return [(u,W)for u,z,W in compact(g,k,e,dom=0) if sum(u)==e]
@cache
def tab(g,k,e):
    Y=coltab(g,k,e)
    return len(Y),ints(x for u,w in Y for x in w)
def coverfast(g,X,t,e):
    n,B=tab(g,t,e)
    if not n:return 99
    L.setup(len(g),ints(g),5,t)
    L.first(ints(X))
    z=(ct.c_int*n)()
    L.costs_ys(n,B,4,z)
    return min(5,min(z))
def increase(g,C,p,t):
    m=len(g)
    for q in range(t+1):
        for u,X in coltab(g,5,C[4]+q):
            if all(x.bit_count()<=5 for x in X):yield u,X
        if q<2:continue
        seen=set()
        for u,X in coltab(g,5,C[4]+q-2):
            for a,z in enumerate(X):
                for x,y in combinations(bits(((1<<m)-1)^z),2):
                    if not g[x]>>y&1 or z.bit_count()>3:continue
                    if u[x]+g[x].bit_count()>=4 or u[y]+g[y].bit_count()>=4:continue
                    W=tuple(sorted((*X[:a],*X[a+1:],z|(1<<x)|(1<<y)),reverse=True))
                    if W in seen:continue
                    seen.add(W)
                    yield tuple(d+int(i==x or i==y)for i,d in enumerate(u)),W
def info(m,p=386):
    for i,g,d,C,V in map(json.loads,open('row%d-%d-0.jsonl'%(m,p))):
        Q={tuple(v):(r,x) for v,(s,r,x) in V if s==p}
        if Q:yield i,tuple(g),tuple(C),Q
def firstpass(m,depth=2,start=0,step=1):
    stats=Counter();subtot=Counter()
    T=monotonic()
    with open('heads%d-%d-%d.jsonl'%(m,depth,start),'w')as out:
        for i,g,C,Q in info(m):
            if i%step!=start:continue
            n=0
            for z,X in increase(g,C,386,max(x//v.count(5) for v,(r,x)in Q.items())):
                e=sum(z)-C[4];W=20-len(g)-sum(z)
                @cache
                def cost(t,u):return coverfast(g,X,t,C[t-1]+u)
                for v,(r,x) in Q.items():
                    if e*v.count(5)>x:continue
                    A=[0]*(r-e+1)
                    for t in [5,4,3][:2+(depth>=4)]:
                        k=v.count(t)-(t==5)
                        if not k:continue
                        w=[]
                        for j in range(min(depth if t>=4 else 2,r-e+1)):
                            w.append(cost(t,j))
                            if w[-1]==0:break
                        w.append(0)
                        for _ in range(k):A=[min(A[b-l]+w[l]for l in range(min(b+1,len(w))))for b in range(r-e+1)]
                        if A[-1]>W:break
                    stats[0]+=1
                    if A[-1]>W:continue
                    stats[1]+=1;n+=1
                    subtot[''.join(map(str,v))]+=1
                    print(json.dumps([i,v,z,X,A[-1],W,r,x]),file=out)
            if n or i%10==0:print(i,n,stats,round(monotonic()-T,1),flush=True)
            out.flush()
            coltab.cache_clear();tab.cache_clear()
    print('final',m,stats,subtot,round(monotonic()-T,1),flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:firstpass(*map(int,p.split(',')))
