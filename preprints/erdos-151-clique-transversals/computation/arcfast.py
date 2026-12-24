"""Monotone restoration variants. Used only for discovery."""
from cycleword import *
from functools import cache

@cache
def arc(g,x,Y):
    L=positions(g,x,Y)
    return L,len(L),g[x].bit_count()

def step(g,e,x,L,k,c,b,n,a,mode):
    if not L:return a
    r=rule(n,k)
    if not b and c==4:
        if mode>=1:r=1
    if not b and c==3 and k==2 and mode>=2:r=1
    p=update(e,a,L,r)
    if not b and c==4 and mode>=3:
        for i in L:
            if not p:break
            sub=tuple(j for j in L if j!=i)
            p &= allbit(e,proj(e,a,sub),i)
    if not b and mode>=4 and c==4 and k>=2 and p:
        from cleanrestore import anylow
        anyw=0
        m={}
        for sel in anylow(c,k):
            vi=p
            for z in bits(sel):
                if z not in m:
                    v=a
                    for i,j in enumerate(L):
                        v &= word(e)^blue(e,j) if z>>i&1 else blue(e,j)
                    m[z]=proj(e,v,L)
                vi&=m[z]
                if not vi:break
            anyw|=vi
        p=anyw
    return p

def fast(g,w,mode=0,up=12,show=False):
    e=len(edges(g));size=len(g)
    full=word(e)
    A=[full]*(1<<size)
    A[0]=bad(g)
    Q=deque([0])
    here={0}
    while Q:
        S=Q.popleft();here.remove(S)
        if not A[S]:return False
        for x in bits(S):
            T=S^(1<<x)
            h=A[T]&A[S]
            if h!=A[T]:
                if not h:return False
                A[T]=h
                if T not in here:Q.appendleft(T);here.add(T)
        if S.bit_count()>=up:continue
        for x in bits((1<<size)-1-S):
            n=7+w[x]-(g[x]&S).bit_count()
            if n>7:continue
            L,k,c=arc(g,x,g[x]&~S)
            val=step(g,e,x,L,k,c,w[x],n,A[S],mode)
            T=S|(1<<x)
            h=val&A[T]
            if h!=A[T]:
                if not h:return False
                A[T]=h
                if T not in here:Q.append(T);here.add(T)
    return A if show else True

def profilefast(n,t,k,mode,up=12):
    tot=passnum=0
    result={}
    for a,g in enumerate(classes(n)):
        if sum(map(int.bit_count,g))!=t:continue
        good=[]
        for w in weights(n,k):
            if any(z.bit_count()>h+4 for z,h in zip(g,w)):continue
            tot+=1
            if fast(g,w,mode,up):good.append(w)
        if good:
            print(a,len(good),good[:2],flush=True)
            result[a]=good
        passnum+=len(good)
    print(n,t,k,mode,passnum,'/',tot,flush=True)
    return result
if __name__=='__main__':
    import sys
    profilefast(*map(int,sys.argv[1:]))
