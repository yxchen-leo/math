"""Explore lower bounds on the neighborhood degree excess with elementary rules."""
from twinsel import *
from pathlib import Path
import json,sys,time
def shapes(n,t):
    f='links11_%d.json'%t if n==11 else 'links%d.json'%n
    for a,v in enumerate(json.load(open(f))):
        if sum(map(int.bit_count,v))==t:yield a,tuple(v)

def scan(n,t,k,mode=0):
    start=time.time()
    hits=Counter()
    f='weak%d_%d_%d_%d.jsonl'%(n,t,k,mode)
    with open(f,'w') as out:
        for a,g in shapes(n,t):
            m=tuple(max(0,x.bit_count()-4) for x in g)
            if sum(m)>k:continue
            hits[0]+=1
            for v in weights(n,k-sum(m)):
                w=tuple(x+y for x,y in zip(m,v))
                hits[1]+=1
                if not easy(g,w):continue
                hits[2]+=1
                if not fast(g,w,mode):continue
                hits[3]+=1
                out.write(json.dumps([a,w])+'\n')
                out.flush()
            works.cache_clear()
            bad.cache_clear()
            if hits[0]%100==0:print('at',a,hits,round(time.time()-start),flush=True)
    print('final',n,t,k,mode,hits,round(time.time()-start),flush=True)
if __name__=='__main__':scan(*map(int,sys.argv[1:]))
