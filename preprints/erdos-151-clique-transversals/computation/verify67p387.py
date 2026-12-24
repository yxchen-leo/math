"""Regular groups at score threshold 387."""
from verify67ninepairs import *
def extra(g,d,C,v):
    m=len(g);F=(1<<m)-1
    maxe=4*m-d-sum(C[j-1]for j in v)
    b=v.count(5);a=v.count(4)
    A,B,C3=[tops(g,t,maxe+C[t-1]) if t in v else ()for t in [5,4,3]]
    miss=scores(g)
    room=tuple(4-v.bit_count()for v in g)
    table=powers(g,A,room)
    assert min(v)>=3
    @lru_cache(100000)
    def go(c,q,start,h,z,y):
        if not table(b,h):return -50
        if not (c+q):
            best=-50
            for u in miss:
                r=tuple(t-((u&~y)>>i&1) for i,t in enumerate(h))
                if table(b,r):best=max(best,sum(r)-b*C[4])
            return best
        Y=C3 if c else B
        best=-50
        for i in range(start,len(Y)):
            k,t,_=Y[i]
            if any(u>p for u,p in zip(k,h)):continue
            r=tuple(p-u for u,p in zip(k,h))
            val=go(max(c-1,0),q-(c==0),0 if c==1 else i,r,z|t,y|(z&t))
            best=max(best,val)
        return best
    return go(v.count(3),a,0,room,0,0)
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


def run(g,C,v):
    m=len(g)
    r=4*m-sum(map(int.bit_count,g))-sum(C[t-1] for t in v)
    assert 0<=r<6
    stats=Counter()
    for z,X in cols(g,5,C[4]+min(1,r)):
        assert min(z)>=0 and sum(z)>=C[4] and sum(z)==sum(map(int.bit_count,X))-m
        stats['full']+=1
        Q=cost(g,X,v,C,r+C[4]-sum(z))
        if Q[-1]>20-sum(map(int.bit_count,X)):continue
        stats['initial']+=1
        assert v.count(4)+v.count(5)>=8
        if join(g,C,v,X):
            stats['final']+=1
            print('case',g,v,X,flush=True)
    print(m,g,v,r,stats['full'],stats['initial'],stats['final'],flush=True)
    return stats

def regular():
    base=[0,4,6,7,8,10]
    a0=[0,1,1,2,2,2]
    for a in range(6):
        for g in range(a+1):
            for q in range(1+min(10-a,[10,9,8,5,2,0][a])):
                d=a-g+q
                u=2*a+2*g+q
                s,t=(g+a0[d//2],g+a0[(d+1)//2])
                if (g,a,q)==(4,5,0):continue
                assert base[s]+base[t]>=u+(g<5)*((s==5)+(t==5)),(a,g,q)
def proof():
    regular()
    allstats=Counter()
    for m in (10,9,8):
        counts=Counter()
        bounds=Counter()
        for g in small_graphs(m,4):
            g=tuple(g)
            D=sum(map(int.bit_count,g))
            C=costs(g,4)
            if 274+4*m+cap(4,C,4*m-D)[0]<387 or not maximal(g,4,387-337-4*m,C):continue
            assert m in (8,9)
            opts=supercheck(g,D,C,387)
            assert all(q[1]<=388 for q in opts)
            for v in sorted({q[2] for q in opts}):
                counts[v]+=1
                assert min(v)>=2 and v.count(5)>=(5 if m==8 else 3)
                r=4*m-D-sum(C[t-1] for t in v)
                want=2 if m==8 else 1
                if r>want:r=extra(g,D,C,v)
                bounds[r]+=1
                assert 0<=r<=want,(g,v,r)
                allstats+=run(g,C,v)
        print('passed',m,counts,'slack',bounds,flush=True)
    print('total full, initial, final',allstats['full'],allstats['initial'],allstats['final'])
    assert allstats['final']==0
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    proof()

