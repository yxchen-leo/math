from reserve9 import *
def covers(X,m):
    return tuple(sum((a>>i)&1 for a in X)-1 for i in range(m))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def fits(a,b):return all(x<=y for x,y in zip(a,b))
def rtable(g,X,t,C,r,room):
    m=len(g);F=(1<<m)-1
    best=defaultdict(lambda:99)
    for j in range(r+1):
        A=[(v,W)for v,W in cols(g,t,C[t-1]+r) if sum(v)==C[t-1]+j and fits(v,room)]
        for (v,W),z in zip(A,mr(g,X,[W for v,W in A],5)):
            u=F^union(W)
            z=min(6,z)
            if z<best[v,u]:best[v,u]=z
    ans=[]
    for (v,u),cost0 in sorted(best.items(),key=lambda z:(sum(z[0][0]),z[1],-z[0][1].bit_count())):
        if cost0>=99:continue
        if any(p<=cost0 and not u&~i and fits(w,v) for w,i,p,_ in ans):continue
        ans.append((v,u,cost0,sum(v)))
    return sorted(ans,key=lambda z:z[2]*2+z[3])
def join(g,C,v,X,trace=False):
    m=len(g)
    z=covers(X,m)
    room=tuple(4-t.bit_count()-w for t,w in zip(g,z))
    if min(room)<0:return False
    a=v.count(5)-1;d=v.count(4)
    assert a+d==8
    r=sum(room)-C[4]*a-C[3]*d
    w=20-sum(map(int.bit_count,X))
    opt={j:rtable(g,X,j,C,r,room)for j in [4,5]}
    if not all(opt.values()):return False
    B=scores(g)
    if trace:print(len(opt[4]),len(opt[5]),r,w,room,flush=True)
    @cache
    def small(i,j,f):
        if f<0:return 99
        if not (i+j):return 0
        t=4 if j else 5
        return min([p+small(i-(t==5),j-(t==4),f-h+C[t-1])for k,u,p,h in opt[t]]or[99])
    @lru_cache(150000)
    def fit(i,j,cap,W,start,z,y):
        f=sum(cap)-i*C[4]-j*C[3]
        if small(i,j,f)>W:return False
        if not j:
            if not any(all(cap[l]>0 for l in bits(q&~y))for q in B):return False
            if not i:return True
        t=4 if j else 5
        q=opt[t]
        for idx in range(start,len(q)):
            h,u,p,b=q[idx]
            if p>W or b>C[t-1]+f or not fits(h,cap):continue
            if fit(i-(t==5),j-(t==4),sub(cap,h),W-p,idx if j!=1 else 0,z|u,y|(z&u)):return True
        return False
    return fit(a,d,room,w,0,0,0)
def check(m,j):
    g,d,C,v=cases(m)[j];T=monotonic()
    r=4*m-d-sum(C[t-1] for t in v)
    stats=Counter();sol=[]
    for e in range(r//3+1):
        for X in (actual(g,C[4]) if e else [W for z,W in cols(g,5,C[4])]):
            stats[e,'total']+=1
            Q=cost(g,X,v,C,r-e)
            if Q[-1]>20-sum(map(int.bit_count,X)):continue
            stats[e,'initial']+=1
            if join(g,C,v,X):
                sol.append(X)
                stats[e,'final']+=1
    print(m,j,stats,sol[:1],round(monotonic()-T,2),flush=True)
    json.dump(sol,open('res%d-%d.json'%(m,j),'w'))
if __name__=='__main__':
 import sys
 for j in sys.argv[1:]:check(*map(int,j.split(',')))
