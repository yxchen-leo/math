"""Dominating-set condition combined with simultaneous row capacities."""
from dom68 import *
from math import prod

def powers(g,cols):
    sizes=[5-d.bit_count() for d in g]
    place=[prod(sizes[:i]) for i in range(len(g))]
    n=prod(sizes)
    all_=(1<<n)-1
    def addr(w):return sum(x*y for x,y in zip(w,place))
    @cache
    def gate(i,j):
        s=place[i]
        t=s*sizes[i]
        return all_//((1<<t)-1)*((1<<t)-(1<<(s*j)))
    def flag(v):
        x=all_
        for i,a in enumerate(v):
            if a:x&=gate(i,a)
        return x
    steps=[(addr(v),flag(v)) for v,m,z in cols]
    tab=[all_]
    for k in range(1,10):
        a=0
        for s,mask in steps:a|=(tab[-1]<<s)&mask
        tab.append(a)
    return lambda b,a:(not any(x<0 for x in a) and tab[b]>>addr(a)&1)

def supercheck(g,d,c,minp=388,verbose=False):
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
        possible.append((score,v))
        for t in v:lim[t]=max(lim[t],free+c[t-1])
    if not possible:return []
    high={}
    def get(t):
        if t==2:return [(tuple([0]*n),F,())]
        if t not in high:
            high[t]=tops(g,t,lim[t])
            if verbose:print(t,len(high[t]),flush=True)
        return high[t]
    table=powers(g,get(5))
    missed={}
    for b in range(1<<n):
        if any(b&g[i] for i in bits(b)):continue
        nc=F
        for i in bits(b):nc&=~g[i]
        missed.setdefault(b.bit_count(),set()).add(nc)
    @cache
    def left(k,multi):
        z={b&~multi for b in missed[k]}
        return [a for a in z if not any(a!=t and t&a==t for t in z)]
    def split(cap,M):return tuple(x-(M>>i&1) for i,x in enumerate(cap))
    def fill(v,cap,start,zero,multi,b,k):
        if not table(b,cap):return False
        if not v:return any(table(b,split(cap,M)) for M in left(k,multi))
        if sum(c[t-1] for t in v)+b*c[-1]>sum(cap):return False
        t=v[0]
        opts=get(t)
        for i in range(start,len(opts)):
            vec,missing,_=opts[i]
            if any(a>z for a,z in zip(vec,cap)):continue
            nxt=tuple(z-a for a,z in zip(vec,cap))
            if fill(v[1:],nxt,i if len(v)>1 and v[1]==t else 0,zero|missing,multi|(zero&missing),b,k):return True
        return False
    opt=[]
    for k in sorted(missed,reverse=True):
        for score,vs in sorted(possible,reverse=True):
            b=vs.count(5)
            if fill(vs[:9-b],room,0,0,0,b,k):
                opt.append((k,score+274+4*n,vs));break
    return opt

def run(n,where):
    start=monotonic()
    with open('superdom%d_%d.jsonl'%(n,where),'w') as f:
        stats=Counter()
        for i,(g,d,c,s,z) in enumerate(map(json.loads,open('packs68_%d.jsonl'%n))):
            if z is None or i<where:continue
            u=supercheck(tuple(g),d,c)
            stats[(d,max((r[0] for r in u),default=-1),max((r[1] for r in u),default=0))]+=1
            print(json.dumps((g,d,c,s,u)),file=f,flush=True)
            if u: print(n,i,d,u[:1],round(monotonic()-start),flush=True)
        print(n,'done',stats,round(monotonic()-start),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
