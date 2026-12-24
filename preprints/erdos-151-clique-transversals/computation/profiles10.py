from twinsel import *
from bubble import valid, lowopts
from pathlib import Path
import json,time,sys

def valid10(g,w):
    # suppress all pairs at the top codegree for c up to five
    return all(i.bit_count()<=j+4 for i,j in zip(g,w)) and easy(g,w)

def scan(n,t,k,opts=True):
    W=list(weights(n,k))
    count=Counter(); start=time.time()
    gs=classes(n)
    for a,g in enumerate(gs):
        if sum(map(int.bit_count,g))!=t:continue
        minimum=tuple(max(0,x.bit_count()-4) for x in g)
        if sum(minimum)>k:continue
        results=[]
        for w in W:
            if any(x>y for x,y in zip(minimum,w)):continue
            count[0]+=1
            if not easy(g,w):continue
            count[1]+=1
            if not valid(g,w):continue
            count[2]+=1
            if not fast(g,w,2):continue
            count[3]+=1
            results.append(w)
            if opts and len(results)>3:break
        if results:print(a,g,len(results),results[0],flush=True)
        if a%40==0:print('progress',a,count,round(time.time()-start),flush=True)
        works.cache_clear()
        lowopts.cache_clear()
    print('finished',n,t,k,count,round(time.time()-start),flush=True)
if __name__=='__main__':scan(*map(int,sys.argv[1:]))
