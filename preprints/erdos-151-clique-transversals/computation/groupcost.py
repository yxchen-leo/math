"""Exploratory exact group costs for the independent row bound."""
from residual import gen,triangle
from links import bits
from collections import Counter
from functools import cache
import time,sys,json

def costs(G,r,Y=None,rows=None,limit=None):
    n=len(G);full=(1<<n)-1
    if Y is None:Y=G
    # G is actual adjacencies. Use rows=offset degree data for local room.
    if rows is None:rows=[a.bit_count() for a in Y]
    entries=[0]
    for i,x in enumerate(G):
        entries+=[m|(1<<i) for m in entries if not x&m]
    v=[0]*(full+1)
    for i in range(1,full+1):
        b=i.bit_length()-1
        a=i^(1<<b)
        v[i]=max(v[a],1+v[a&~G[b]])
    opts=sorted([m for m in entries if v[full^m]<=r],key=int.bit_count,reverse=True)
    allow=sum(1<<i for i,d in enumerate(rows) if d<=r)
    budget=sum(r-d for d in rows)
    if limit is not None:budget=min(budget,limit)
    hist=[]
    for t in range(1,r+2):
        lo=max(0,n-t) if t==r+1 else hist[-1] if t>1 else 0
        if t==r:
            lo=max(lo,n-max(2*r,r+1+max(map(int.bit_count,G))))
        best=budget+1
        if best<=lo:hist.append(best);continue
        loads=rows[:]
        def walk(start,k,used,cover,bags):
            nonlocal best
            if k==t:
                best=used
                return
            for j in range(start,len(opts)):
                m=opts[j]
                if t==r+1 and (t-k)*m.bit_count()+used+cover.bit_count()<2*n-t:break
                new=used+(cover&m).bit_count()
                if new>=best:continue
                if any(loads[i]>r for i in bits(m)):continue
                if any(v[avail&~m]+cnt>r for avail,cnt in reversed(bags)):continue
                for i in bits(m):loads[i]+=1
                walk(j,k+1,new,cover|m,bags+[(avail&~m,cnt+1) for avail,cnt in bags])
                for i in bits(m):loads[i]-=1
                if best==lo:return
        walk(0,0,0,0,[(full,0)])
        assert best>=lo,(G,t,best,lo)
        hist.append(best)
    return tuple(hist)

def cap(r,costs,budget):
    # u<=score(j1)+score(j2) for an allocation on two rounds
    scores={4:[0,4,6,7,8,10],3:[0,4,5,6,8],2:[0,3,4,6],1:[0,2,4]}[r]
    opt=[(0,()) for i in range(budget+1)]
    for _ in range(13-r):
        opt=[max((opt[a-c][0]+scores[j+1],opt[a-c][1]+(j+1,)) for j,c in enumerate(costs) if c<=a)
             for a in range(budget+1)]
    return opt[budget]

def main(r,fs):
    start=time.time()
    for n in fs:
        prof=Counter()
        print('now',n,flush=True)
        with open('room%d_%d.jsonl'%(r,n),'w') as f:
            for i,g in sorted(enumerate(gen(n,r)),key=lambda t:sum(map(int.bit_count,t[1]))):
                d=sum(map(int.bit_count,g))
                b=r*n-d
                rates=costs(g,r)
                sc,alloc=cap(r,rates,b)
                raw=4+30*(13-r)+4*n+sc
                prof[raw]+=1
                if raw>=388+12*(4-r)-3 or i%100==0:
                    print(n,i,d,rates,raw,alloc,round(time.time()-start,2),flush=True)
                print(json.dumps([g,d,rates,raw,alloc]),file=f,flush=True)
        print(n,prof,round(time.time()-start,2),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),list(map(int,sys.argv[2:])))

