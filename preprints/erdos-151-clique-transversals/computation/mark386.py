from verify68marked import *
from verify67low import initrow,compact
import json
def run(n,k,goal,t=1):
    D=Counter();S=Counter();T=monotonic()
    out=open(f'mark{k}_{n}_{goal}.jsonl','w')
    if k==2:miss=(3,)
    elif k==3:miss=(2,)
    else:miss=(3,3)
    V=[(v,274+4*n+sum((6,6,6,7,8,10)[a]for a in v))for v in combinations_with_replacement(range(2,6),9)if all(x<=y for x,y in zip(v,miss)) or v[0]<=2]
    pool=[(v[5-3]if False else v.count(3),v.count(4),v.count(5),s,v) for v,s in V if s>=goal]
    @cache
    def coarse(d,mx):
        r=4*n-d
        return any(a*max(0,n-max(8,5+mx))+b*(n-5)<=r for _,a,b,s,v in pool)
    for p in small_graphs(n-k,4):
        A=[x for x in arms(p,4) if 0<x.bit_count()<=3]
        if not A:continue
        for K,U in net(k):
            for G,d in make(4,n,k,p,A,K,U):
                D['all']+=1
                if not coarse(sum(d),max(4,max(map(int.bit_count,G)))):continue
                D['coarse']+=1
                room=tuple(4-x for x in d);r=sum(room)
                if n>13:print('14',sum(d));return
                initrow(G,room)
                C=[0,0,0,0,n-5]
                V=pool
                for j in (5,4,3):
                    if not V:break
                    lo=C[j-1]
                    hi=max([C[j-1]+(r-sum(C[h]*v.count(h+1)for h in range(2,5)))//v.count(j)for _,a,b,s,v in V if v.count(j)]or [-1])
                    q=hi+1
                    if hi>=lo:
                        for e in range(lo,hi+1):
                            if compact(G,j,e,limit=32):q=e;break
                    C[j-1]=q
                    V=[row for row in V if sum(C[h]*row[-1].count(h+1)for h in range(2,5))<=r]
                if not V:continue
                D['tight']+=1
                S.update((s,v)for _,a,b,s,v in V)
                print(json.dumps([G,d,C,[v for _,a,b,s,v in V]]),file=out,flush=True)
    print('total',n,k,goal,D,round(monotonic()-T,1),S.most_common(10),flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]:
        k,start,end,p=map(int,z.split(','))
        for n in range(start,end+1):run(n,k,p)
