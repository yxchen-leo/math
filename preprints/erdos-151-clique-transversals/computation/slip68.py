from verify68rows import *
from verify68high import independent
import json,sys
def test(n,eps,extra,degree,lim=0):
    C=Counter()
    keep=[]
    for g,d,c,s,t in map(json.loads,open('room4_%d.jsonl'%n)):
        g=tuple(g)
        D=[x.bit_count()for x in g]
        if max(D)<degree:continue
        if 274+4*n+cap(4,c,4*n-d+extra)[0]<388+eps:continue
        for x,a in enumerate(D):
            if a<degree:continue
            z=D[:];z[x]-=extra
            if lim and a==degree:
                Y=((1<<n)-1)^g[x]^(1<<x)
                dd=sum((g[i]&Y).bit_count() for i in bits(Y))
                if dd>lim:continue
            # ignore the per-group row bound at x
            c1=costs(g,4,rows=z)
            if 274+4*n+cap(4,c1,4*n-d+extra)[0]<388+eps:continue
            C['cases']+=1
            t=maximal(g,4,388+eps-337-4*n,c1,z)
            if t:keep.append([g,x,d,a,t[:2]])
    print('slip',n,eps,extra,degree,lim,C,len(keep),flush=True)
    print(keep[:5],flush=True)
    return keep
if __name__=='__main__':
    for ex in (1,2,3):
        test(9,2,ex,3,8)
    test(10,2,2,4)

