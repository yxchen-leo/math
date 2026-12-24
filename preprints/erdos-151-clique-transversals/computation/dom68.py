from packs68 import *
from itertools import combinations_with_replacement

def tops(g,t,ceiling):
    n=len(g)
    F=(1<<n)-1
    tmp={}
    for vec,cs in enumeratecolumns(g,4,t,ceiling):
        u=0
        for m in cs:u|=m
        tmp[vec,F^u]=cs
    ret=[]
    for (v,Q),idn in sorted(tmp.items(),key=lambda e:(sum(e[0][0]),-e[0][1].bit_count())):
        if any(not Q&~Z and all(x>=y for x,y in zip(v,h)) for h,Z,_ in ret):continue
        ret.append((v,Q,idn))
    return ret

def check(g,d,c,minp=388,verbose=False):
    n=len(g);F=(1<<n)-1
    room=tuple(4-u.bit_count() for u in g)
    scores=[6,7,8,10]
    goal=minp-274-4*n
    possible=[]
    lim={t:-1 for t in range(2,6)}
    for v in combinations_with_replacement(range(2,6),9):
        score=sum(scores[t-2] for t in v)
        if score<goal:continue
        free=sum(room)-sum(c[t-1] for t in v)
        if free<0:continue
        possible.append(tuple(reversed(v)))
        for t in v:lim[t]=max(lim[t],free+c[t-1])
    if not possible:return None
    high={}
    def get(t):
        if t==2:return [(tuple([0]*n),F,())] # arbitrary misses
        if t not in high:
            high[t]=tops(g,t,lim[t])
            if verbose:print(t,len(high[t]),flush=True)
        return high[t]
    @cache
    def dom(w):
        # Can rows in w dominate the remainder through an independent
        # selection of at most four possible bare neighbors of v?
        left=F^w
        if not left:return 1
        possible=0
        for i in bits(w):possible|=g[i]
        if left&~possible:return 0
        def search(mask,need):
            if not need:return True
            i=(need&-need).bit_length()-1
            return any(search(mask&~g[z],need&~g[z]) for z in bits(g[i]&mask))
        return search(w,left)
    # Choose patterns for the non-full groups first.
    @cache
    def fill(v,cap,start,zero,multi):
        if not v:
            slack=sum((x>0)<<j for j,x in enumerate(cap))
            return () if dom(slack|multi) else None
        if sum(c[t-1] for t in v)>sum(cap):return None
        t=v[0]
        opts=get(t)
        for i in range(start,len(opts)):
            vec,missing,_=opts[i]
            if any(a>b for a,b in zip(vec,cap)):continue
            left=tuple(b-a for a,b in zip(vec,cap))
            add_multi=multi|(missing&zero)
            add_zero=zero|missing
            if t==5:
                slack=sum((x>0)<<j for j,x in enumerate(left))
                if not dom(slack|add_multi):continue
                add_zero=0
            remaining=fill(v[1:],left,i if len(v)>1 and v[1]==t else 0,add_zero,add_multi)
            if remaining is not None:return ((t,vec,missing),)+remaining
        return None
    for vs in possible:
        v=tuple(sorted(vs))
        result=fill(v,room,0,0,0)
        if result is not None:
            return (v,result)
    return None

def scan(n):
    start=monotonic()
    with open('dom68_%d.jsonl'%n,'w') as f:
        stats=Counter()
        for i,(g,d,c,s,z) in enumerate(map(json.loads,open('packs68_%d.jsonl'%n))):
            if z is None:continue
            u=check(tuple(g),d,c)
            stats[(d,None if u is None else u[0])]+=1
            print(json.dumps((g,d,c,s,u)),file=f,flush=True)
            if u: print(n,i,d,u[0],round(monotonic()-start),flush=True)
        print(n,'done',stats,round(monotonic()-start),flush=True)
if __name__=='__main__':scan(int(sys.argv[1]))

