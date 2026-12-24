from profiles10 import *
from bubble import lowopts,directed
from peel import side
def scan11(t,k):
    gs=[tuple(g) for g in json.load(open('links11_%d.json'%t))]
    W=list(weights(11,k))
    counts=Counter(); qstart=time.time()
    with open('res11_%d.jsonl'%t,'w') as f:
        for a,g in enumerate(gs):
            minimum=tuple(max(0,x.bit_count()-4) for x in g)
            for q in weights(11,k-sum(minimum)):
                w=tuple(x+y for x,y in zip(minimum,q))
                counts[0]+=1
                if not easy(g,w):continue
                counts[1]+=1
                if not valid(g,w):continue
                counts[2]+=1
                f.write(json.dumps((a,w))+'\n')
            if a%1000==0:print(a,len(gs),counts,round(time.time()-qstart),flush=True)
            works.cache_clear()
            lowopts.cache_clear()
            directed.cache_clear()
    print(t,'end',counts,flush=True)
if __name__=='__main__':scan11(*map(int,sys.argv[1:]))
