from head386 import *
def rates(g,C,X,t,room,r,depth,maximum=5):
    F=(1<<len(g))-1
    ans=[]
    for e in range(C[t-1],C[t-1]+min(depth,r+1)):
        Y=[(v,Z)for v,Z in coltab(g,t,e)if fits(v,room)]
        if not Y:continue
        mm=mr(g,X,[Z for v,Z in Y],maximum)
        temp={}
        for (v,Z),p in zip(Y,mm):
            q=F^union(Z)
            w=v,q
            z=min(maximum+1,p)
            if z<temp.get(w,99):temp[w]=z
        for (v,q),z in sorted(temp.items(),key=lambda a:(-a[0][1].bit_count(),a[1])):
            if any(u<=z and not q&~mask and fits(cost,v) for cost,mask,u,j in ans):continue
            ans.append((v,q,z,e))
    if r>=depth:ans.append(((0,)*len(g),F if t!=5 else 0,0,C[t-1]+depth))
    return sorted(ans,key=lambda p:p[3]+2*p[2])
def goods(g,C,X,v,r,x,depth,real=0,trace=False):
    m=len(g);F=(1<<m)-1
    z=covers(X,m)
    room=tuple(4-u.bit_count()-d for u,d in zip(g,z))
    k=v.count(5)-1;h=v.count(4)
    r-=sum(z)-C[4];x-=sum(z)-C[4]
    assert min(room)>=0 and x>=0
    W=20-sum(map(int.bit_count,X))
    B=scores(g)
    opt={t:rates(g,C,X,t,room,min(r,x) if t==5 and real else r,depth)for t in (4,5)}
    if trace:print(k,h,r,x,W,room,list(map(len,opt.values())),flush=True)
    @cache
    def low(i,j,e):
        if e<0:return 99
        if i+j==0:return 0
        t=4 if j else 5
        return min([u+low(i-(t==5),j-(t==4),e+C[t-1]-b)for v,q,u,b in opt[t]]or [99])
    @lru_cache(200000)
    def walk(i,j,cap,budget,W,z,y,start):
        if low(i,j,budget)>W:return False
        if not j:
            if not any((q&~y).bit_count()<=budget and all(cap[d]>0 for d in bits(q&~y)) for q in B):return False
            if not i:return True
        t=4 if j else 5
        for idx in range(start,len(opt[t])):
            v,q,u,b=opt[t][idx]
            a=budget-b+C[t-1]
            if a<0 or u>W or not fits(v,cap):continue
            if walk(i-(t==5),j-(t==4),sub(cap,v),a,W-u,z|q,y|(z&q),idx if j!=1 else 0):return True
        return False
    ok=walk(k,h,room,r,W,F if k+h<8 else 0,F if k+h<7 else 0,0)
    if trace:print(ok,walk.cache_info(),flush=True)
    return ok
def again(m,depth,pre=0,start=0,step=1,allstages=0):
    data={i:(g,C)for i,g,C,P in info(m)}
    files=['heads%d-2-0.jsonl'%m] if not pre else sorted(Path().glob('second%d-%d-*.jsonl'%(m,pre)))
    T=monotonic();D=Counter();U=Counter();last=-1
    with open('second%d-%d-%d.jsonl'%(m,depth,start),'w')as out:
        for a in files:
            for z in map(json.loads,open(a)):
                i,v,mask,X,e,b,r,x=z
                if i%step!=start:continue
                if i!=last:
                    coltab.cache_clear()
                    if last>=0:print(m,depth,last,D,U[last],round(monotonic()-T,2),flush=True)
                    last=i
                g,C=data[i]
                D[0]+=1
                if all(goods(g,C,tuple(X),tuple(v),r,x,h,real=not 2 in v and not 3 in v)for h in (range(1,depth+1)if allstages else [depth])):
                    D[1]+=1;U[i]+=1
                    print(json.dumps(z),file=out,flush=True)
        print('final',m,depth,D,U,round(monotonic()-T,2),flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:again(*map(int,p.split(',')))
