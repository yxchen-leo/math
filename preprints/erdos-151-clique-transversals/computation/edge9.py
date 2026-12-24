"""Correlated endpoint tests on every oriented edge of maximum-degree 9 critical graphs."""
from flow9 import *
@cache
def smallQ(v,t):
    return small({x for x in v if not x&1 and not x>>(2**t-1)})
@cache
def agree(P,Q,t):
    for p in P:
        m=full(t)
        for z in bits(p):m&=incompatible(t)[z]
        if any(q&~m==0 for q in Q):return True
    return False
@cache
def directed(g,x,code,checks):
    t=g[x].bit_count()
    P=touch(g,x)[1]
    ans=[]
    for h,i,p in cut2(len(g),t,code,checks):
        if not agree(P,smallQ(pack(h,i,p),t),t):continue
        a=ALL.index(h)
        r=tuple(h[y].bit_count() for y in p)
        ans.append((a,i,p,r))
    return ans
@cache
def dom(g,x,hard,checks):
    return frozenset((a,i,r) for a,i,p,r in directed(g,x,hard,checks))
@cache
def domain(g,H):
    return [dom(g,x,(H>>x)&1,tuple(test2(g,H,x)))for x in range(len(g))]
def clean(g,U):
    # Arc consistency at an xy rim edge: read c_xy from both candidate links.
    while True:
        new=[]
        for x,C in enumerate(U):
            D=C
            for k,y in enumerate(bits(g[x])):
                j=list(bits(g[y])).index(x)
                S={q[j] for a,i,q in U[y]}
                if len(S)<3:
                    D=frozenset((a,i,q) for a,i,q in D if q[k] in S)
            if not D:return None
            new.append(D)
        if new==U:return U
        U=new
def experiment():
    pairs=defaultdict(list)
    D={}
    for a,g in enumerate(ALL):
        for H in masks(g):
            T=clean(g,domain(g,H))
            if T:D[a,H]=T
    print('raw',len(D),flush=True)
    while True:
        R=defaultdict(set)
        for (a,H),T in D.items():
            g=ALL[a]
            for x,C in enumerate(T):
                for b,i,p in C:
                    R[b,i,touch(g,x)[0]].add((a,x))
        old=sum(len(C) for T in D.values()for C in T)
        for a,H in list(D):
            g=ALL[a]
            T=clean(g,[frozenset((b,i,p) for b,i,p in C if (b,i) in R[a,x,H>>x&1])
                       for x,C in enumerate(D[a,H])])
            if not T:del D[a,H]
            else:D[a,H]=T
        sz=sum(len(C) for T in D.values() for C in T)
        print('clean',len(D),sz,flush=True)
        if sz==old:break
    for j,g in enumerate(ALL):
        L=[H for i,H in D if i==j]
        if L:print(j,len(L),min(map(int.bit_count,L)),sum(touch(g,i)[0] for i in range(len(g))),flush=True)
    return D
def collect(D,file='edge9.json'):
    C=Counter()
    items=[]
    ids={}
    def no(B):return ids.setdefault(B,len(ids))
    allS=[]
    for (a,H),T in D.items():
        g=ALL[a]
        left=[no(tuple(sorted({(b,i,touch(g,x)[0])for b,i,p in atom})))for x,atom in enumerate(T)]
        for x,C in enumerate(left):allS.append((a,x,(H>>x)&1))
        m,k=supply(g)[3:]
        for M in goodM(g,H):
            u,v=feature(g,H,M)[3:]
            items.append([a,H,M,len(g),star(g,H),u-m,v-k,left])
    with open(file,'w')as f:json.dump([items,list(ids)],f)
    print(len(items),len(ids),len(set(allS)),flush=True)
if __name__=='__main__':collect(experiment())
