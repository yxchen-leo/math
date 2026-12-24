"""Filter a projected state by every pattern in a witnessing fiber."""
from rimplus import *
from tristar import choices
from links import bad as canblock

def compress(h,index,keep):
    return tuple(sum(1<<j for j,u in enumerate(index) if (h[a]>>u)&1) for a in index)

@cache
def chart(b,i,p,live):
    h=classes(len(p[1]))[b] if False else G8[b]
    t=tuple(y for j,y in enumerate(p) if live>>j&1)
    other=tuple(bits(255^(1<<i)^h[i]))
    H=compress(h,t+other,0)
    return choices((len(t),0,H))

@cache
def fullsets(h,t,other):
    H=compress(h,t+other,0)
    return choices((len(t),0,H)),not canblock(H)

@lru_cache(4096)
def ports(g,x,opts,T,n):
    out=set()
    all_open=True
    for b,i,p in opts:
        h=classes(n)[b]
        targets=tuple(y for j,y in zip(bits(g[x]),p) if T>>j&1)
        other=tuple(bits(((1<<n)-1)^(1<<i)^h[i]))
        Z,univ=fullsets(h,targets,other)
        out.update(Z)
        all_open=all_open and univ
    # packets with every color available as an individual singleton yield only the trivial rule
    k=T.bit_count()
    out=sorted(out,key=int.bit_count)
    small=[]
    for t in out:
        justified=0
        for u in small:
            if t&u==u:justified|=u
        if justified!=t:small.append(t)
        if len(small)==(1<<k) and all(z.bit_count()==1 for z in small):break
    return tuple(small),all_open

def narrow(e,a,L,opts):
    # A word can survive only if it lies in an available packet,
    # with every word of that packet present in the same fiber.
    if len(opts)==(1<<len(L)) and all(p.bit_count()==1 for p in opts):return a
    m={}
    final=0
    for pat in opts:
        valid=word(e)
        output=0
        for z in bits(pat):
            if z not in m:
                high=lift(e,z,L)
                m[z]=(proj(e,a&high,L),high)
            v,t=m[z]
            valid&=v
            if not valid:break
            output|=t
        final|=valid&output
        if final==a:break
    assert not final&~a
    return final

def teststrong(g,w,ll,watch=False):
    n=len(g);e=len(edges(g));size=len(g)
    full=word(e)
    A=[full]*(1<<size)
    A[0]=bad(g)
    Q=deque([0])
    here={0}
    def shrink(T,p,urgent=False):
        if p==A[T]:return False
        s=p&A[T]
        if s==A[T]:return False
        A[T]=s
        if T not in here:
            if urgent:Q.appendleft(T)
            else:Q.append(T)
            here.add(T)
        return True
    while Q:
        S=Q.popleft();here.remove(S)
        if not A[S]:return False
        for x in bits(S):
            if shrink(S^(1<<x),A[S],True):
                if not A[S^(1<<x)]:return False
        for x in bits((1<<size)-1-S):
            n=7+w[x]-(g[x]&S).bit_count()
            if n>7 and x not in ll:continue
            T=S|(1<<x)
            L,k,c=arc(g,x,g[x]&~S)
            if not L:
                if n>7:continue
                val=A[S]
            elif x in ll:
                ps,open_=ports(g,x,ll[x],g[x]&~S,8+w[x])
                bound=narrow(e,A[S],L,ps)
                if not bound:return False
                shrink(S,bound,True)
                if not open_:continue
                val=proj(e,bound,L)
            else:val=step(g,e,x,L,k,c,w[x],n,A[S],2)
            if shrink(T,val) and not A[T]:return False
    if watch: print('after',A[0].bit_count())
    return A[0]

def possible_strong(g,w,p,watch=False):
    p=p.copy()
    first=teststrong(g,w,p,watch)
    if not first:return None
    while True:
        changed=False
        for x in list(p):
            prev=p[x]
            if len(prev)<=1:continue
            group={}
            for a in prev:
                key=tuple(ports(g,x,(a,),T,8+w[x]) for T in range(1<<len(g)) if T&~g[x]==0)
                group.setdefault(key,[]).append(a)
            if len(group)==1:continue
            keep=[]
            for opts in group.values():
                p[x]=tuple(opts)
                if teststrong(g,w,p): keep+=opts
            if not keep:return None
            p[x]=tuple(keep)
            if len(keep)<len(prev):changed=True
        if not changed:break
    return p

def read(t,k):
    for line in open('types9_%d_%d.jsonl'%(t,k)):
        a,w,p=json.loads(line)
        yield a,tuple(w),{int(x):tuple((b,i,tuple(q)) for b,i,q in data) for x,data in p.items()}

def apply_all(t,k,allow=None):
    total=Counter(); left=Counter()
    f=open('narrow9_%d_%d.jsonl'%(t,k),'w')
    for a,w,p in read(t,k):
        if allow is not None and a not in allow:continue
        g=classes(9)[a]
        pp=possible_strong(g,w,p)
        total[a]+=1
        if pp:
            left[a]+=1
            f.write(json.dumps((a,w,pp))+'\n');f.flush()
            if left[a]<=2: print(a,w,{x:set(b for b,i,q in pp[x]) for x in pp},flush=True)
    print('total',total,left,flush=True)
    f.close()

if __name__=='__main__':
    import sys
    apply_all(*map(int,sys.argv[1:]))
