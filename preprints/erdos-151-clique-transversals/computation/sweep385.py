from trip385 import *
def stats(m,start=0,end=1000,ex=0,upto=5):
    D=Counter();T=monotonic();st=Counter()
    for index,(j,g,d,C,V) in enumerate(map(json.loads,open(f'row{m}-385-0.jsonl'))):
        if index<start or index>=end:continue
        g=tuple(g);stat=Counter()
        Q={tuple(v):(r,x)for v,(s,r,x)in V if s==385}
        if not Q:continue
        bound=max(x//v.count(5)for v,(r,x) in Q.items())+ex
        goodX=defaultdict(list)
        for z,X in increase(g,C,385,bound):
            e=sum(z)-C[4]
            W=20-m-sum(z)
            @cache
            def single(t,u):return coverfast(g,X,t,C[t-1]+u)
            for v,(r,x) in Q.items():
                if e*v.count(5)>x+v.count(5)*ex or e>x:continue
                stat[0]+=1
                A=[0]*(r-e+1)
                for t in [5,4]:
                    k=v.count(t)-(t==5)
                    if not k:continue
                    w=[]
                    for i in range(min(2,r-e+1)):
                        w.append(single(t,i))
                        if w[-1]==0:break
                    w.append(0)
                    for _ in range(k):A=[min(A[b-l]+w[l]for l in range(min(b+1,len(w))))for b in range(r-e+1)]
                    if A[-1]>W:break
                if A[-1]>W:continue
                stat[1]+=1
                for dep in range(2,upto+1):
                    if not goods(g,C,X,v,r,x,dep):break
                    stat[dep]+=1
                else:goodX[v].append(X)
        if goodX:
            for v,LX in goodX.items():
                st[v]+=len(LX)
                print('left',j,v,len(LX),Q[v],flush=True)
            with open(f'sweep{m}-{start}-x{ex}.jsonl','a')as f:print(json.dumps([j,g,d,C,[(v,Q[v],LX)for v,LX in goodX.items()]]),file=f)
        D+=stat
        coltab.cache_clear();tab.cache_clear()
        if index%10==0 or monotonic()-T>120:
            print('progress',m,index,j,[D[i]for i in range(upto+1)],round(monotonic()-T,1),flush=True)
    print('done',m,D,st,round(monotonic()-T,1),flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:stats(*map(int,s.split(',')))
