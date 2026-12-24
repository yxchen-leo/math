"""Order 67: conflicting pairs on row triangles at potential 386."""
from verify68marked import *
from verify67low import initrow,compact,opts
from verify68pay import styles

def target():
    table=[[max(u for u,g,a,q in styles(2,w)
             if a+j<=5 and q<=[0,2,5,8,13,17][5-a-j])for w in range(6)]for j in (0,1,2,3)]
    for j in (0,1,2,3):
        val=[0]+[-10000]*9
        for i in range(9):
            val=[max(val[s-w]+table[j if i==0 else 0][w]for w in range(min(s,5)+1))for s in range(10)]
        print('label caps',j,table[j],val)
        if j==2:assert val[9]==162

def screen(n,k):
    D=Counter();T=monotonic()
    p=386+k
    def allowed(v):
        # A conflict component of order 3 or more, or two components of order 2.
        if k==2:return v[0]<=3
        if k==3:return v[0]<=2
        return v[0]<=2 or v[1]<=3
    V=[v for v in combinations_with_replacement(range(2,6),9)if allowed(v)
       and 274+4*n+sum((6,6,6,7,8,10)[a]for a in v)>=p]
    @cache
    def coarse(total,mx):
        c=max(0,n-max(8,5+mx))
        return any(v.count(4)*c+v.count(5)*(n-5)<=4*n-total for v in V)
    for g in small_graphs(n-k,4):
        A=[x for x in arms(g,4) if 0<x.bit_count()<=3]
        if not A:continue
        for K,U in net(k):
            for G,d in make(4,n,k,g,A,K,U):
                D['all']+=1
                if not coarse(sum(d),max(4,max(map(int.bit_count,G)))):continue
                D['coarse']+=1
                assert n<=13
                room=tuple(4-x for x in d);tot=sum(room)
                assert min(room)>=0
                initrow(G,room,False)
                C=[0,0,0,0,n-5]
                def need(v):return sum(C[z-1]for z in v)
                pool=[v for v in V if need(v)<=tot]
                for j in (5,4,3):
                    if not any(j in v for v in pool):continue
                    lo=C[j-1]
                    hi=max(lo+(tot-need(v))//v.count(j)for v in pool if j in v)
                    q=hi+1
                    for e in range(lo,hi+1):
                        if compact(G,j,e,limit=64):q=e;break
                    C[j-1]=q
                    pool=[v for v in pool if need(v)<=tot]
                if not pool:continue
                D['tight']+=1
                W=opts(G,d,C,p,calc=False,room=room,insert=False)
                assert not any(v in W for v in pool),(n,k,G,d,pool,W)
    print('marked',n,k,D['all'],D['coarse'],D['tight'],0,round(monotonic()-T,2),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    target()
    for k in list(map(int,sys.argv[1:])) or [2,3,4,5]:
        for n in range(9,15):screen(n,k)
    print('complete')
