"""CSP on eight-vertex neighbor links. Applies to hosts using every triangle.
Discovery only."""
from essentials import *
from restore import lowtypes,G8,place
from stars import antichain
from functools import cache,lru_cache
import json
@lru_cache(2048)
def onetarget(g,x,opts,T):
    out=[]
    for b,i,p in opts:
        h=G8[b]
        targets=tuple(y for j,y in zip(bits(g[x]),p) if T>>j&1)
        rem=255^(1<<i)^(h[i]^sum(1<<j for j in targets))
        out.extend(place(h,targets,rem))
    return antichain(out)

@lru_cache(256)
def lift(e,p,L):
    a=word(e)
    for i,j in enumerate(L):
        a &= word(e)^blue(e,j) if p>>i&1 else blue(e,j)
    return a

def apply(e,a,L,options):
    if not options:return 0
    if len(options)==(1<<len(L)):return proj(e,a,L)
    anyw=0
    one={}
    for sel in options:
        vi=word(e)
        for z in bits(sel):
            if z not in one:one[z]=proj(e,a&lift(e,z,L),L)
            vi&=one[z]
            if not vi:break
        anyw|=vi
        if anyw==word(e):break
    return anyw

def test(g,w,ll,watch=False):
    n=len(g);e=len(edges(g));size=len(g)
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
        for x in bits((1<<size)-1-S):
            n=7+w[x]-(g[x]&S).bit_count()
            if n>7:continue
            L,k,c=arc(g,x,g[x]&~S)
            T=S|(1<<x)
            if not L:val=A[S]
            elif not w[x]:val=apply(e,A[S],L,onetarget(g,x,ll[x],g[x]&~S))
            else:val=step(g,e,x,L,k,c,w[x],n,A[S],2)
            h=val&A[T]
            if h!=A[T]:
                if not h:return False
                A[T]=h
                if T not in here:Q.append(T);here.add(T)
    if watch:print('surviving',A[0].bit_count(),flush=True)
    return True

def propagate(g,w,watch=False):
    zz=list(i for i in range(len(g)) if not w[i])
    ll={}
    for x in zz:
        def ok(b,i,p):
            h=G8[b]
            for j,y in zip(bits(g[x]),p):
                if h[y].bit_count()==4 and w[j]==0:return False
            return True
        ll[x]=tuple(c for c in lowtypes(g,w,x) if ok(*c))
        if not ll[x]:return False
    def rev():
        change=False
        for x in zz:
            N=list(bits(g[x]))
            def ok(b,i,p):
                for j,y in zip(N,p):
                    if w[j]:continue
                    ax=list(bits(g[j])).index(x)
                    if not any(G8[d][q[ax]].bit_count()==G8[b][y].bit_count() for d,t,q in ll[j]):return False
                return True
            L=tuple(c for c in ll[x] if ok(*c))
            if len(L)<len(ll[x]):
                change=True
                ll[x]=L
        return change
    while rev():
        if not all(ll.values()):return False
    if watch:print('types',[(x,len(Y),{b for b,i,p in Y}) for x,Y in ll.items()],flush=True)
    if not test(g,w,ll,watch):return False
    while True:
        change=False
        for x in zz:
            orig=ll[x]
            groups={}
            for o in orig:
                key=tuple(onetarget(g,x,(o,),T) for T in range(1<<len(g)) if T&~g[x]==0)
                groups.setdefault(key,[]).append(o)
            if len(groups)==1:continue
            remain=[]
            for vals in groups.values():
                ll[x]=tuple(vals)
                if test(g,w,ll):remain+=vals
            if not remain:return False
            ll[x]=tuple(remain)
            if len(remain)<len(orig):change=True
        while rev():
            change=True
            if not all(ll.values()):return False
        if not change:break
    if watch:print('final',[(x,len(Y),{b for b,i,p in Y}) for x,Y in ll.items()],flush=True)
    return ll
def shortlist(n,t,k):
    import os
    f='short%d_%d_%d.json'%(n,t,k)
    if os.path.exists(f):
        return {int(a):list(map(tuple,v)) for a,v in json.load(open(f)).items()}
    from bubble import valid
    d={}
    for a,g in enumerate(classes(n)):
        if sum(map(int.bit_count,g))!=t:continue
        ok=[]
        for w in weights(len(g),k):
            if any(z.bit_count()>h+4 for z,h in zip(g,w)):continue
            if not easy(g,w) or not valid(g,w):continue
            if fast(g,w,2):ok.append(w)
        if ok:d[a]=ok
        works.cache_clear()
    json.dump(d,open(f,'w'))
    return d

if __name__=='__main__':
    import sys
    n,t,k=map(int,sys.argv[1:])
    dd=shortlist(n,t,k)
    print('start',sum(map(len,dd.values())),flush=True)
    for a,W in dd.items():
        g=classes(n)[a]
        passed=0
        for w in W:
            p=propagate(g,w,k<=6)
            if p:
                passed+=1
                if passed<=2:print(a,w,flush=True)
        print('result',a,passed,'/',len(W),flush=True)
