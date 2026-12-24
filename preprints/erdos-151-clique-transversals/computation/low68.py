from verify69 import *
import sys,json
from pathlib import Path
def chunk(n,t,k,mincase):
    eight=[g for g in graphs(8) if min(map(int.bit_count,g))>=2 and blocked(g)]
    data=json.load(open('links%d.json'%n))
    read=list(map(json.loads,open('weak%d_%d_%d_0.jsonl'%(n,t,k))))
    print('start',len(read),flush=True)
    tt=monotonic()
    stats=Counter()
    with open('low68_%d_%d_%d_%d.jsonl'%(n,t,k,mincase),'w') as out:
        for j,(a,w) in enumerate(read):
            if j<mincase:continue
            g=tuple(data[a])
            p=refine(g,w,blocked(g),eight)
            if p is not None:
                pp={x:sorted(set((eight.index(h),tuple(h[j].bit_count() for j in perm)) for h,i,perm in P)) for x,P in p.items()}
                print(json.dumps((a,w,pp)),file=out,flush=True)
                stats[a]+=1
                print(a,w,flush=True)
            if (j+1)%10==0:print('progress',j+1,round(monotonic()-tt),flush=True)
        print('done',len(read),stats)
if __name__=='__main__':chunk(*map(int,sys.argv[1:]))

