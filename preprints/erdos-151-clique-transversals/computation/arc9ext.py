from nine67 import *
from itertools import permutations
@cache
def compressed(p):
    # Remove a packet only if every word already occurs in a subpacket.
    small=[]
    for a in sorted(p,key=int.bit_count):
        z=0
        for b in small:
            if b&a==b:z|=b
        if z!=a:small.append(a)
    return tuple(sorted(small))
@cache
def pre(h,i,p):
    return tuple(pack(h,i,tuple(p[j] for j in bits(m))) for m in range(1<<len(p)))
@cache
def profiles(active,t):
    return [((h,i,p),pre(h,i,p)) for h in active for i,z in enumerate(h) if z.bit_count()==t for p in permutations(bits(z))]
def dat(n,t,active):
    opt=profiles(active,t)
    return {key:v for key,v in opt if not(n==8 and len(key[0])==8 and t==4)}
@cache
def skip(P):
    return set(P)=={0}
@cache
def aux(t,p):
    return any(x==0 for x in p),compressed(frozenset(z for x in p for z in x))
def relax(g,D,B=None,show=False):
    n=len(g)
    e=len(pairs(g))
    A=[full(e)]*(1<<n)
    A[0]=blocked(g) if B is None else B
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
            if not reduce(S^(1<<x),A[S],True):return None
        for x in bits((1<<n)-1-S):
            r=(g[x]&S).bit_count()
            L,live=arc(g,x,g[x]&~S)
            h,P=D[x][live]
            if L:
                v=narrow(A[S],e,L,P)
                if not reduce(S,v,True):return None
            if h:continue
            v=project(A[S],e,L)
            if not reduce(S|(1<<x),v):return None
    return A
@cache
def trait(pr):
    return tuple((0 in p,compressed(p)) for p in pr)
def traits(keys):
    return tuple((any(0 in p for p in row),compressed(frozenset(z for p in row for z in p)))for row in zip(*keys))
def examine(h,active):
    return [dat(len(h),x.bit_count(),active) for x in h]
def test():
    start=monotonic()
    active=tuple(ALL)
    op=[traits([r for k,r in profiles(active,t)]) if t>=2 else None for t in range(5)]
    for t in range(2,5):
        X=Counter([trait(r) for k,r in profiles(active,t)])
        print(t,'profiles',len(X),'reduce',[(x[0],len(x[1]),min([z.bit_count() for z in x[1]]))for x in op[t]],flush=True)
    for j,g in enumerate(ALL):
        if sum(map(int.bit_count,g))<24:continue
        L=[op[x.bit_count()] for x in g]
        A=relax(g,L)
        if A is None:print('failed',j,flush=True);continue
        print(j,sum(map(int.bit_count,g)),A[0].bit_count(),blocked(g).bit_count(),round(monotonic()-start,1),flush=True)
if __name__=='__main__':test()
