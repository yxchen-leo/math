"""Higher-order links for the order-68 argument.
All inputs are generated. No graph files or SAT solvers are used.
Run with the files links.py, verify69.py in the same directory.
"""
from verify69 import *
from itertools import combinations
from links import canonical

# Generate the marked residual graphs. The induced subgraph obtained by
# removing vertices can only gain forbidden pairs. So it also has free
# number at most r if we mark every currently triangle-free edge.
def free_exists(g,r):
    n=len(g)
    bare=[sum(1<<j for j in bits(g[i]) if not g[i]&g[j]) for i in range(n)]
    def choose(S,T,k):
        if k==1:return bool(T)
        while T.bit_count()>=k:
            x=T.bit_length()-1
            T-=1<<x
            forbidden=bare[x]
            for y in bits(S&g[x]):forbidden|=g[x]&g[y]
            if choose(S|(1<<x),T&~forbidden,k-1):return True
        return False
    return choose(0,(1<<n)-1,r+1)

@cache
def small_graphs(n,r):
    if n==1:return ((0,),)
    out=set()
    for g in small_graphs(n-1,r):
        ds=[row.bit_count() for row in g]
        # The last vertex is chosen to have minimum degree d.
        for d in range(max(0,n-1-[0,2,5,8][r-1]),min(r,1+min(ds))+1):
            need=sum(1<<i for i,u in enumerate(ds) if u<d)
            if need.bit_count()>d:continue
            opts=[i for i,u in enumerate(ds) if d<=u<r]
            for A in combinations(opts,d-need.bit_count()):
                m=need+sum(1<<i for i in A)
                if any(not independent(g,m&g[y]) for y in bits(m)):continue
                h=tuple(u+(((m>>i)&1)<<(n-1)) for i,u in enumerate(g))+(m,)
                if not free_exists(h,r):out.add(canonical(h))
    return tuple(sorted(out))

def obstruction54():
    c=Counter()
    for g in small_graphs(10,4):
        d=sum(map(int.bit_count,g))
        if d>26:continue
        c[d]+=1
        # Only degree-four graphs require this extra check by (24).
        if max(map(int.bit_count,g))<4:continue
        alpha=[0]*1024
        for u in range(1,1024):
            i=u.bit_length()-1
            a=u^(1<<i)
            alpha[u]=max(alpha[a],1+alpha[a&~g[i]])
        pool=[u for u in range(1024) if independent(g,u)]
        def rec(j,k,miss,charged,tests):
            if k==4:return True
            for i in range(j,len(pool)):
                u=pool[i]
                cost=charged+(u&~miss).bit_count()
                if cost>1:continue
                if any(g[z].bit_count()==4 for z in bits(u&~miss)):continue
                extra=[(m&~u,t+1) for m,t in tests]
                if any(alpha[m]+t>5 for m,t in reversed(extra)):continue
                if rec(i,k+1,miss&~u,cost,tests+extra):return True
            return False
        assert not rec(0,0,1023,0,[(1023,0)])
    print('cutoff (54)',sorted(c.items()),flush=True)

def elevencase(t):
    counts=Counter()
    for g in shapes(11,t,0):
        D=list(map(int.bit_count,g))
        ii=[x for x,d in enumerate(D) if d==2]
        if len(ii)<3:continue
        B=blocked(g)
        if not B:continue
        counts['links']+=1
        for S in combinations(ii,3):
            w=tuple(0 if i in S else 4-u for i,u in enumerate(D))
            assert sum(w)==38-t
            counts['choices']+=1
            if not eligible(g,w):continue
            counts['protected']+=1
            assert not propagate(g,w,B,{}),(g,w)
    print('11 cases',t,counts,flush=True)

@cache
def forced(h,i):
    # All pairs of edges (iy,ab), i not in {a,b}, whose colors always
    # agree or always disagree in a blocked coloring of h.
    B=blocked(h);es=pairs(h);e=len(es)
    assert B
    out=set()
    for j,(u,v) in enumerate(es):
        if i not in (u,v):continue
        y=u+v-i
        for k,(a,b) in enumerate(es):
            if i in (a,b):continue
            diff=col(e,j,0)^col(e,k,0)
            if not B&diff or not B&~diff:
                out.add((y,((1<<a)|(1<<b))&h[i]))
    return tuple(sorted(out))

@lru_cache(8192)
def protected(g,w,x,y,extra):
    seen=1<<x
    while True:
        old=seen
        for i,t in enumerate(g):
            if i==y or (extra>>i&1):continue
            if (t&seen).bit_count()>w[i]:seen|=1<<i
        if old==seen:break
    color={y:0}
    stack=[y]
    while stack:
        z=stack.pop()
        for i in bits(g[z]&~seen):
            if i in color:
                if color[z]==color[i]:return True
            else:color[i]=1-color[z];stack.append(i)
    return False

def placements(g,w,eight):
    low={}
    if len(g)==9 and any(b<=1 and row.bit_count()==5 for b,row in zip(w,g)):
        return None
    for x,b in enumerate(w):
        if b:continue
        pts=tuple(bits(g[x]))
        opts=[]
        for h in eight:
            for i,r in enumerate(h):
                if r.bit_count()!=len(pts):continue
                for p in permutations(bits(r)):
                    inv=dict(zip(p,pts))
                    if any(h[t].bit_count()==4 and not w[u] for t,u in inv.items()):continue
                    if not all(protected(g,w,x,inv[y],sum(1<<inv[z] for z in bits(ex)))
                               for y,ex in forced(h,i)):continue
                    opts.append((h,i,p))
        if not opts:return None
        low[x]=tuple(opts)
    return low

def stronger(g,w,B,eight):
    low=placements(g,w,eight)
    if low is None or not propagate(g,w,B,low):return None
    while True:
        changed=False
        for x in low:
            prev=low[x]
            groups={}
            for a in prev:
                key=tuple(allowed((a,),T) for T in range(1<<g[x].bit_count()))
                groups.setdefault(key,[]).append(a)
            if len(groups)==1:continue
            keep=[]
            for group in groups.values():
                low[x]=tuple(group)
                if propagate(g,w,B,low):keep.extend(group)
            if not keep:return None
            low[x]=tuple(keep)
            if len(keep)<len(prev):changed=True
        if not changed:return low

def search(n,t,k,coverage=None):
    eight=[g for g in graphs(8) if min(map(int.bit_count,g))>=2 and blocked(g)]
    assert len(eight)==7
    start=monotonic()
    stats=Counter()
    for g in shapes(n,t,k):
        B=blocked(g)
        if not B:continue
        stats['links']+=1
        m=budget(g)
        arc.cache_clear()
        if stats['links']%20==0:print('progress',n,t,stats,round(monotonic()-start),flush=True)
        for comb in combinations_with_replacement(range(n),k-sum(m)):
            w=tuple(b+comb.count(i) for i,b in enumerate(m))
            stats['weights']+=1
            if not eligible(g,w):continue
            stats['protected']+=1
            if not propagate(g,w,B,{}):continue
            stats['basic']+=1
            low=stronger(g,w,B,eight)
            if low is None:continue
            stats['left']+=1
            if coverage:coverage(g,w,eight,low)
            else:print('survivor',g,w,flush=True)
    print('done',n,t,k,stats,round(monotonic()-start),flush=True)
    if not coverage:assert stats['left']==0

if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError('Assertions are required.')
    for mode in sys.argv[1:] or ['small','fast','slow']:
        if mode=='small':
            obstruction54()
            for t in (38,36,34):elevencase(t)
        elif mode=='fast':
            for n,t,k in [(10,34,4),(10,36,2),(9,30,6),(9,32,4)]:
                search(n,t,k)
        elif mode=='slow':search(10,32,6)
        elif mode=='extra':search(9,32,7)
        else:raise ValueError(mode)
