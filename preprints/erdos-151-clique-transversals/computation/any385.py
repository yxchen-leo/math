from flex385 import *
def test(g,C,X,v,r,x,num=1,depth=3,limit=0,detail=False):
    for k in combinations(range(len(X)),num):
        q=sum(1<<i for i in k)
        if tight(g,C,X,v,r,x,depth,5,detail,4,True,q):return True
    return False
def examine(m,p=386,amount=1,depth=3,start=0,end=10000,diff=0):
    Z=Counter();A=Counter();R=Counter();J=Counter();time0=monotonic()
    with open(f'any{m}-{p}-{amount}-{depth}-{start}-{diff}.jsonl','w')as f:
        for i,(j,g,d,C,V) in enumerate(map(json.loads,open(f'row{m}-{p}-0.jsonl'))):
            if i<start or i>=end:continue
            g=tuple(g)
            V=[(tuple(v),s,r,x)for v,(s,r,x)in V if s>=p]
            if not V:continue
            Xh=set();Q=defaultdict(list)
            for z,X in increase(g,C,p,diff):
                X=tuple(sorted(X,reverse=True))
                if X in Xh or max(map(int.bit_count,X))>4:continue
                Y=orbit(g,X); Xh.update(Y)
                for v,s,r,x in V:
                    if sum(z)>C[4]+x:continue
                    Z[s]+=len(Y)
                    if test(g,C,X,v,r,x,amount,depth):Q[v].extend(Y);A[s]+=len(Y)
            if Q:
                print(json.dumps([i,j,g,C,[[v,s,r,x,Q[v]]for v,s,r,x in V if Q.get(v)]]),file=f,flush=True)
                for v,s,r,x in V:
                    if Q.get(v):R[s,''.join(map(str,v))]+=1;J[x]+=1
            if i%20==0:print(i,Z,A,round(monotonic()-time0,1),flush=True)
            sym.cache_clear();raw.cache_clear();coltab.cache_clear();coversB.cache_clear()
    print('final',m,Z,A,R,J,round(monotonic()-time0,1),flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:examine(*map(int,s.split(',')))
