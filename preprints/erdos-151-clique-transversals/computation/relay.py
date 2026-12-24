"""Exterior boundary, S ignored incident rim positions, P prepaid subset of S.
For the other rim positions test every previous assignment on common spokes.
The new vertex may choose any assignment compatible with the exterior color.
"""
from paystar import *
from itertools import permutations
def submasks(m):
    s=m
    while True:
        yield s
        if not s:break
        s=(s-1)&m
@cache
def restrictors(b,I):
    # m includes v as bit b. Outcomes w with no two types of agreements.
    M=I|(1<<b)
    choices=[]
    for m in submasks(M):
        z=0
        for w in range(1<<(b+1)):
            if not (w&m) or (w|m)&M==M:z|=1<<w
        choices.append(z)
    return minimal(frozenset(choices))
@cache
def flat(b,I):
    M=I|(1<<b)
    return sum(1<<w for w in range(1<<(b+1)) if (w&M)in(0,M))
@cache
def dominated(K):
    # remove supersets
    kept=[]
    for a in sorted(K,key=int.bit_count):
        if not any(u&a==u for u in kept):kept.append(a)
    return tuple(kept)
@cache
def package(b,inc,K):
    d=len(inc)
    top=(1<<d)-1
    E=[(K|(K<<(1<<b)),)]
    same=[flat(b,i)for i in inc]
    B=[restrictors(b,i)for i in inc]
    for S in range(1,1<<d):
        i=S.bit_length()-1
        E.append(dominated(frozenset(x&q for x in E[S^(1<<i)] for q in B[i])))
    flatset=[(1<<(1<<(b+1)))-1]
    for P in range(1,1<<d):
        i=P.bit_length()-1
        flatset.append(flatset[P^(1<<i)]&same[i])
    A=[]
    for S in range(1<<d):
        A.append(sum(1<<P for P in submasks(S) if all(z&flatset[P] for z in E[top^S])))
    return tuple(A)
@cache
def arrange(d,order):
    F=tuple(1<<j for j in order)
    M=[0]
    for i in range(1,1<<d):
        x=i.bit_length()-1
        M.append(M[i^(1<<x)]|F[x])
    return tuple(M)
@cache
def rearrange(sig,order):
    d=len(order)
    R=arrange(d,order)
    P=[0]*len(sig)
    for i,v in enumerate(sig):P[R[i]]=sum(1<<R[j]for j in bits(v))
    return tuple(P)
@cache
def signatures(g,i):
    H,inc=project(g,i)
    b=len(H)
    out=set()
    for K in packets(H):
        if K and (K&1 or (K>>((1<<b)-1))&1):
            # an all-equal extension pays every position.
            continue
        if K:out.add(package(b,inc,K))
    return tuple(out)
@cache
def minimal_tables(D):
    C=[]
    for u in sorted(set(D),key=lambda u:sum(map(int.bit_count,u))):
        if any(all(b&a==b for a,b in zip(u,v))for v in C):continue
        C.append(u)
    return tuple(C)
@cache
def profile_table(n,d,mods=(8,9),typed=False):
    groups=defaultdict(set)
    for hgt in mods:
        if n==hgt==d+4:continue
        for h in readlinks(hgt):
            for i,r in enumerate(h):
                if r.bit_count()!=d:continue
                for p in permutations(range(d)):
                    vals=tuple(h[y].bit_count() for y in bits(r))
                    f=tuple(vals[p.index(j)] for j in range(d))
                    for sig in signatures(h,i):
                        if sig[0]:continue
                        groups[(hgt,f) if typed else None].add(rearrange(sig,p))
    return {k:minimal_tables(frozenset(v))for k,v in groups.items()}
def describe(sig):
    n=len(sig).bit_length()-1
    return tuple((S,maximal(tuple(bits(W)))) for S,W in enumerate(sig) if W and all(S==t or S&t!=t or v!=W for t,v in enumerate(sig)))
def test():
    for n in [(8,),(9,),(8,9)]:
        for d in range(2,min(5,max(n)-4)+1):
            D=profile_table(10,d,n).get(None,())
            print(n,d,len(D),flush=True)
            for sig in D[:2]:print('  ',describe(sig),flush=True)
if __name__=='__main__':test()
