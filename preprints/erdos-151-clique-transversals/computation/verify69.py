"""Finite part of the strict-excess lemma. Run with Python >= 3.10.
No stored graph lists, results, solvers or third-party modules are read.
Rows of graphs are bitmasks. A set of assignments of e binary colors is
represented by an integer with 2**e bits. All indices start at zero.
"""
from collections import Counter, deque
from functools import cache, lru_cache
from itertools import combinations_with_replacement, permutations
from time import monotonic
from links import bits, canonical, graphs, independent

TARGETS = {(9,28):6, (9,30):5, (9,32):3,
           (10,32):5, (10,34):3, (10,36):1,
           (11,34):3, (11,36):1}
EXCEPTION = (384,448,352,208,296,148,14,43,23)
RESIDUAL = (0,2,1,1,0,0,0,1,1)
def pairs(g):
    return [(i,j) for i,x in enumerate(g) for j in bits(x) if i<j]

def budget(g):
    return tuple(max(0,u.bit_count()-4) for u in g)

def shapes(n,t,k):
    # Identify a vertex of maximum degree d. Its d neighbors are independent.
    # The leftover a vertices span at least two edges by the cut condition.
    assert t>3*n and t%2==0
    seen=set()
    for d in range(4,min(n-4,4+k)+1):
        a=n-d-1
        for y in graphs(a):
            e=len(pairs(y))
            if e<2:continue
            choices=[m for m in range(1,1<<a) if m.bit_count()<d and independent(y,m)]
            for b in combinations_with_replacement(choices,d):
                if d+e+sum(map(int.bit_count,b))!=t//2:continue
                p=tuple(u+sum(((v>>i)&1)<<(a+j) for j,v in enumerate(b)) for i,u in enumerate(y))
                if not all(2<=u.bit_count()<=d for u in p):continue
                g=p+tuple(v+(1<<(n-1)) for v in b)+(((1<<d)-1)<<a,)
                if sum(budget(g))>k:continue
                h=canonical(g) # the actual adjacency rows of some relabeling
                if h in seen:continue
                seen.add(h)
                yield h

@cache
def full(e):
    return (1<<(1<<e))-1

@cache
def col(e,i,c):
    # All words with color c at position i. The bits alternate in runs of 2**i.
    mask=full(e)//(1+(1<<(1<<i)))
    return mask if c==0 else full(e)^mask

def blocked(g):
    edges=pairs(g)
    e=len(edges)
    b=full(e)
    for m in range(1<<len(g)):
        conflict=0
        for i,(x,y) in enumerate(edges):
            c=m>>x&1
            if c==m>>y&1:conflict|=col(e,i,c)
        b&=conflict
        if not b:break
    return b

def protect(g,w,x,y):
    # Delete x; subsequently delete all eligible vertices other than y.
    deleted=1<<x
    while True:
        old=deleted
        for z,u in enumerate(g):
            if z!=y and (u&deleted).bit_count()>w[z]:deleted|=1<<z
        if old==deleted:break
    # The component of the protected vertex must be non-bipartite.
    color={y:0}
    todo=[y]
    while todo:
        z=todo.pop()
        for i in bits(g[z]&~deleted):
            if i in color:
                if color[z]==color[i]:return True
            else:
                color[i]=1-color[z]
                todo.append(i)
    return False

def eligible(g,w):
    for x,u in enumerate(g):
        if w[x] or u.bit_count()!=4:continue
        good=0
        for y in bits(u):
            good+=protect(g,w,x,y)
            if good==2:break
        if good<2:return False
    return True

def project(a,e,L):
    # Existentially forget the listed coordinates, replicating both choices.
    for i in L:
        b=(a | (a>>(1<<i))) & col(e,i,0)
        a=b | (b<<(1<<i))
    return a

def restore(a,e,L,d):
    k=len(L)
    if d==6 and k==2:
        i,j=L
        r=project(a & (full(e)^(col(e,i,0)^col(e,j,0))),e,L)
        r|=project(a&col(e,i,0),e,L) & project(a&col(e,j,0),e,L)
        return r
    if k>0 and (d<=4 or (d<=6 and k>=2 and d-k<=3)):
        r=0
        for i in L:
            p=project(a,e,tuple(j for j in L if i!=j))
            z=p & (p>>(1<<i)) & col(e,i,0)
            r|=z | (z<<(1<<i))
        return r
    return project(a,e,L)

@cache
def packets(h,t):
    # h has at most seven vertices. The first t vertices are marked.
    # For each edge coloring, all allowed spoke patterns are one packet.
    n=len(h)
    assert t<=n<=7
    sets={full(n)}
    for i,j in pairs(h):
        sets={s & ~(col(n,i,c)&col(n,j,c)) for s in sets for c in (0,1)}
    assert 0 not in sets
    return frozenset(project(s,n,range(t,n))&full(t) for s in sets)

@cache
def options(h,i,marked):
    # Delete i and some neighbors of i. Keep the specified neighbors
    # in the same order as the corresponding vertices of the center link.
    ix=marked+tuple(bits(255^(1<<i)^h[i]))
    a=tuple(sum((h[x]>>y&1)<<j for j,y in enumerate(ix)) for x in ix)
    return packets(a,len(marked))

@lru_cache(4096)
def allowed(placements,live):
    out=set()
    for h,i,pp in placements:
        out.update(options(h,i,tuple(pp[j] for j in bits(live))))
    # A packet covered by a union of contained packets adds no words.
    small=[]
    for p in sorted(out,key=int.bit_count):
        union=0
        for q in small:
            if p&q==q:union|=q
        if union!=p:small.append(p)
    return tuple(sorted(small))

@lru_cache(512)
def match(e,L,m):
    a=full(e)
    for j,i in enumerate(L):a&=col(e,i,m>>j&1)
    return a

def narrow(a,e,L,ps):
    # Keep a word only if a whole packet including it lies in its fiber.
    valid=0
    seen={}
    for p in ps:
        accept=full(e)
        mask=0
        for m in bits(p):
            b=match(e,L,m)
            if m not in seen:seen[m]=project(a&b,e,L)
            accept&=seen[m]
            if not accept:break
            mask|=b
        valid|=mask&accept
        if valid==a:break
    assert valid & ~a == 0
    return valid


@cache
def arc(g,x,remain):
    L=tuple(i for i,(y,z) in enumerate(pairs(g)) if
            (y==x and remain>>z&1) or (z==x and remain>>y&1))
    live=sum((remain>>z&1)<<j for j,z in enumerate(bits(g[x])))
    return L,live

def propagate(g,w,B,low):
    n=len(g)
    e=len(pairs(g))
    A=[full(e)]*(1<<n)
    A[0]=B
    queue=deque([0])
    pending={0}
    def reduce(T,v,first=False):
        a=A[T]&v
        if a!=A[T]:
            A[T]=a
            if T not in pending:
                if first:queue.appendleft(T)
                else:queue.append(T)
                pending.add(T)
        return a
    while queue:
        S=queue.popleft()
        pending.remove(S)
        for x in bits(S):
            if not reduce(S^(1<<x),A[S],True):return False
        for x in bits((1<<n)-1-S):
            d=7+w[x]-(g[x]&S).bit_count()
            if d>7:continue
            L,live=arc(g,x,g[x]&~S)
            if L and x in low:
                v=narrow(A[S],e,L,allowed(low[x],live))
                if not reduce(S,v,True):return False
            v=restore(A[S],e,L,d)
            if not reduce(S|(1<<x),v):return False
    return True

def refine(g,w,B,eight):
    if len(g)==9 and any(u.bit_count()==5 and b<=1 for u,b in zip(g,w)):
        return None
    low={}
    for x,b in enumerate(w):
        if b:continue
        keep=[]
        for h in eight:
            for i,u in enumerate(h):
                if u.bit_count()!=g[x].bit_count():continue
                for pp in permutations(bits(u)):
                    if any(not w[y] and h[j].bit_count()==4 for y,j in zip(bits(g[x]),pp)):continue
                    keep.append((h,i,pp))
        if not keep:return None
        low[x]=tuple(keep)
    if not propagate(g,w,B,low):return None
    # Fix one placement at a time, merging trials only if all packet
    # constraints agree. No assumption that different choices are independent.
    while True:
        changed=False
        for x in low:
            groups={}
            prev=low[x]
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

def scan(n,t,k):
    then=monotonic()
    eight=[g for g in graphs(8) if min(map(int.bit_count,g))>=2 and blocked(g)]
    assert len(eight)==7
    counts=Counter()
    for g in shapes(n,t,k):
        counts['generated']+=1
        B=blocked(g)
        if not B:continue
        counts['links']+=1
        m=budget(g)
        arc.cache_clear()
        for p in combinations_with_replacement(range(n),k-sum(m)):
            w=tuple(x+p.count(i) for i,x in enumerate(m))
            counts['weights']+=1
            if not eligible(g,w):continue
            counts['protected']+=1
            if not propagate(g,w,B,{}):continue
            counts['basic']+=1
            final=refine(g,w,B,eight)
            if final is None:continue
            counts['survive']+=1
            assert (g,w)==(EXCEPTION,RESIDUAL),(g,w)
            assert set(final)=={0,4,5,6}
            for x in final:
                pairs_left=set()
                for h,i,q in final[x]:
                    degrees=tuple(h[j].bit_count() for j in q)
                    deficit=24-sum(map(int.bit_count,h))
                    if x==0:
                        assert sum(row.bit_count()==2 for row in h)<=deficit
                        assert 3 in degrees
                    else:assert degrees==(3,3,3)
                    pairs_left.add((eight.index(h),degrees))
                print('exception',g,w,x,tuple(bits(g[x])),sorted(pairs_left),flush=True)
        if counts['links']%500==0: print('progress',n,t,counts['links'],round(monotonic()-then),flush=True)
    assert counts['survive']==int((n,t)==(9,28))
    print('verified',n,t,k,*(counts[a] for a in ['generated','links','weights','protected','basic','survive']),
          'seconds',round(monotonic()-then),flush=True)

if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError("Do not disable assertions")
    print('columns: n t k generated links weights protected basic survive',flush=True)
    keys=[tuple(map(int,z.split(','))) for z in sys.argv[1:]] or list(TARGETS)
    for n,t in keys:
        scan(n,t,TARGETS[n,t])

