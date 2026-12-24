from verify67ninepairs import *
import json,sys
def cases(m):
    for g,d,C,P in map(json.loads,open('joint%d_387_0.jsonl'%m)):
        yield tuple(g),d,tuple(C),list(map(tuple,P))
def sample(m,j,sp=1):
    g,d,C,P=list(cases(m))[j]
    T=monotonic()
    for v in sorted(P,key=lambda v:v.count(5),reverse=True):
        if all(t>=4 for t in v):continue
        r=4*m-d-sum(C[t-1]for t in v)
        stats=Counter();sol=[]
        for z,X in cols(g,5,C[4]+min(r,sp)):
            e=sum(z)-C[4]
            stats[e,'total']+=1
            Q=cost(g,X,v,C,r-e)
            if Q[-1]>20-sum(map(int.bit_count,X)):continue
            stats[e,'initial']+=1
            sol.append((X,e))
        print(m,j,v,r,dict(stats),sol[:1],round(monotonic()-T,2),flush=True)
        json.dump(sol,open('rem%d-%d-%s.json'%(m,j,''.join(map(str,v))),'w'))
if __name__=='__main__':
    if len(sys.argv)<2:
        for m in (9,8):
            for j in reversed(range(len(list(cases(m))))):sample(m,j)
    else:
        for rec in sys.argv[1:]:sample(*map(int,rec.split(',')))

