"""Generalized local peeling with high neighbors, requiring their true
degree before deletion. For a neighbor z of x of degree h, it suffices
to peel h-7 of its neighbors before z. The center x can always be kept
until the last step of this test."""
from peel import *

@lru_cache(None)
def directed(g,v):
    out=set()
    c=g[v].bit_count()
    for b,h in enumerate(G8):
        for i in range(8):
            if h[i].bit_count()!=c:continue
            for phi in permutations(bits(h[i])):
                if not compatible(g,v,h,i,phi):continue
                back=dict(zip(phi,bits(g[v])))
                cases=tuple(sorted((back[y],sum(1<<back[z] for z in bits(P))) for y,P in rigid_cases(b,i)))
                out.add((b,cases))
    return tuple(sorted(out))

@lru_cache(None)
def works(g,w,v,y,P):
    D=1<<v
    while True:
        D1=D
        for i in bits(((1<<len(g))-1)&~(D|P)):
            if (g[i]&D).bit_count()>w[i]: D1|=1<<i
        if D==D1:break
        D=D1
    return not bi(g,y,((1<<len(g))-1)^D)

@lru_cache(None)
def lowopts(g,w,v):
    return sorted({b for b,cs in directed(g,v)
        if all(works(g,w,v,y,P) for y,P in cs)})

def valid(g,w):
    return all(l or lowopts(g,w,x) for x,l in enumerate(w))

def budgets(n,k,m=4):
    if n==0:
        if k==0:yield ()
        return
    for j in range(min(k,m)+1):
        yield from ((j,)+w for w in budgets(n-1,k-j,m))

def minbudget(g,k,full=False):
    for t in range(k+1):
        ws=[]
        for w in budgets(len(g),t):
            if valid(g,w):
                ws.append(w)
                if not full:return [w]
        if ws:return ws
    return []

if __name__=='__main__':
    for a,g in enumerate(G8):
        ws=minbudget(g,8,True)
        print('8',a,sum(ws[0]),len(ws),ws[0])
    for a,g in enumerate(classes(9)):
        t=sum(map(int.bit_count,g))
        if t>=26:
            ws=minbudget(g,31-t,True)
            print('9',a,t,len(ws), *([sum(ws[0]),ws[0]] if ws else []))

