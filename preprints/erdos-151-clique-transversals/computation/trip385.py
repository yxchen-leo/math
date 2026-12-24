from verify67low import *
import json
def good(g,C,X,v,r,x,depth,trace=False,startt=3,ins=True):
    m=len(g);F=(1<<m)-1
    t=len(X)
    hits=union(X)
    z=tuple(max(0,sum(int(y>>i&1)for y in X)-1)for i in range(m))
    room=tuple(4-u.bit_count()-d for u,d in zip(g,z))
    A={3:v.count(3)-(t==3),4:v.count(4)-(t==4),5:v.count(5)-(t==5)}
    r-=sum(z)-C[t-1]
    assert min(room)>=0 and r>=0
    W=4*t-sum(map(int.bit_count,X))
    B=scores(g) if ins else [0]
    T=[k for k in range(startt,6) if A[k]]
    opt={a:rates(g,C,X,a,room,r,depth,maximum=min(9,W))for a in T}
    order=sorted(T,key=lambda a:len(opt[a]))
    if 5 in order:order.remove(5);order.append(5)
    seq=sum(([a]*A[a]for a in order),[]);n=len(seq)
    if trace:print(A,r,x,W,room,list(map(len,opt.values())),flush=True)
    @cache
    def low(i,e):
        if e<0:return 99
        if i==n:return 0
        k=seq[i]
        return min([u+low(i+1,e+C[k-1]-b)for v,q,u,b in opt[k]]or [99])
    @lru_cache(200000)
    def walk(i,cap,budget,W,z,y,start):
        if low(i,budget)>W:return False
        if i==n or seq[i]==5:
            if not any((q&~y).bit_count()<=budget and all(cap[d]>0 for d in bits(q&~y)) for q in B):return False
            if i==n:return True
        k=seq[i]
        for idx in range(start,len(opt[k])):
            v,q,u,b=opt[k][idx]
            a=budget-b+C[k-1]
            if a<0 or u>W or not fits(v,cap):continue
            if walk(i+1,sub(cap,v),a,W-u,z|q,y|(z&q),idx if i+1<n and seq[i+1]==k else 0):return True
        return False
    ok=walk(0,room,r,W,F if n<8 else F^hits,F if n<7 else F^hits if n<8 else 0,0)
    if trace:print(ok,walk.cache_info(),flush=True)
    return ok
def scan(m):
    for j,g,d,C,V in map(json.loads,open(f'row{m}-385-0.jsonl')):
        g=tuple(g)
        for v,(s,r,x) in V:
            if s!=385:continue
            t=max(v)
            count=Counter()
            T=monotonic()
            for q in range((x//v.count(5) if t==5 else r//v.count(4))+1):
                for u,X in coltab(g,t,C[t-1]+q):
                    count[0]+=1
                    for dep in (1,2,3,4,5):
                        if not good(g,C,X,v,r,x,dep):break
                        count[dep]+=1
            print(m,j,v,(s,r,x),count,round(monotonic()-T,2),flush=True)
        coltab.cache_clear()
if __name__=='__main__':
    for s in sys.argv[1:]:scan(int(s))
