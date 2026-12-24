from p387 import *
def join(g,C,v,X,trace=False):
    m=len(g)
    z=covers(X,m)
    room=tuple(4-t.bit_count()-w for t,w in zip(g,z))
    if min(room)<0:return False
    a=v.count(5)-1;d=v.count(4)
    assert a+d<=8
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
    return fit(a,d,room,w,0,(1<<m)-1 if a+d<8 else 0,(1<<m)-1 if a+d<7 else 0)


def run(m,j,v,level=1):
    g,d,C,P=list(cases(m))[j]
    file='rem%d-%d-%s.json'%(m,j,''.join(map(str,v)))
    S=json.load(open(file))
    if not S:return
    T=monotonic()
    keep=[]
    for X,e in S:
        if e>level:continue
        if join(g,C,v,tuple(X)):keep.append((X,e))
    print(m,j,v,len(S),Counter(e for X,e in keep),keep[:1],round(monotonic()-T,2),flush=True)
    json.dump(keep,open('keep'+file,'w'))
if __name__=='__main__':
 for m in (9,8):
    for j,(g,d,C,P) in enumerate(cases(m)):
        for v in P:
            if 3 in v:run(m,j,v)

