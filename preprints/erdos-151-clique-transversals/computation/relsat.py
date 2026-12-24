from relay import *
from time import monotonic
import pycosat,sys
from random import Random

@cache
def project_table(g):
    d=len(g)
    idx=[]
    allm=[]
    rt=[]
    for x,N in enumerate(g):
        m=masks(N)
        rev={q:i for i,q in enumerate(m)}
        idx.append(tuple(rev[k&N]for k in range(1<<d)))
        allm.append(m)
    stops=[]
    for x,u in enumerate(g):
        row=[]
        for q in allm[x]:
            pay=sum(1<<(y*5+idx[y][1<<x].bit_length()-1)for y in bits(q))
            row.append(pay)
        stops.append(tuple(row))
    return idx,allm,stops
@cache
def possiblepay(s,T):
    return maximal(frozenset(j&T for j in bits(s)))
def dynamic(g,sigs,batch=1,seed=0):
    # states: still unfinished vertices and a mask of unneeded incoming links
    idx,allm,stops=project_table(g)
    V=universe(g)
    count=0
    rnd=Random(seed)
    C=set()
    normal=[]
    def walk(f,closed):
        nonlocal count
        if not f:
            count+=1
            yield tuple(normal)
            return
        if (f,closed) in C:return
        options=[]
        for x in bits(f):
            T=idx[x][f]
            incl=closed>>(5*x)&31
            S=T|incl
            a=sigs[x][S]
            if not a:continue
            for p in possiblepay(a,T):
                penalty=(T^p).bit_count()
                rank=penalty+(0 if p==0 else 1)
                options.append((rank,rnd.random(),x,S,p))
        for _,_,x,S,p in sorted(options):
            nf=f^(1<<x)
            nc=(closed&~(31<<(x*5)))|stops[x][p]
            normal.append((x,S,p))
            yield from walk(nf,nc)
            normal.pop()
            if count>=batch:return
        C.add((f,closed))
    yield from walk(V,0)

def run(g,options,maxit=5000,batch=4,restrict=None,trace=False):
    # Allow every local signature. Reject all profiles which admit a common strategy.
    ids=[]
    clauses=[]
    index=0
    bad=[]
    for i,C in enumerate(options):
        L=list(range(index+1,index+1+len(C)));index+=len(C)
        ids.append(L)
        clauses.append(L)
        for a,b in combinations(L,2):clauses.append([-a,-b])
        bad.append({(s,p):tuple(j for j,t in zip(L,C)if not t[s]>>p&1)
                 for s in range(1<<g[i].bit_count()) for p in submasks(s)})
    if restrict:restrict(g,ids,clauses)
    st=monotonic()
    cache=set()
    for iter in range(maxit):
        model=pycosat.solve(clauses)
        if model=='UNSAT':return True,iter,len(cache),round(monotonic()-st,3)
        active=set(i for i in model if i>0)
        ords=tuple(next(k for k,x in enumerate(L)if x in active)for L in ids)
        sigs=tuple(options[x][i]for x,i in enumerate(ords))
        hit=False
        for plan in dynamic(g,sigs,batch,iter):
            forbid=tuple(sorted(j for x,s,p in plan for j in bad[x][s,p]))
            if not forbid:return True,iter+1,len(cache)+1,round(monotonic()-st,3)
            if forbid in cache:continue
            assert not active.intersection(forbid)
            cache.add(forbid)
            clauses.append(list(forbid))
            hit=True
        if not hit:return False,iter,len(cache),round(monotonic()-st,3),ords
        if trace and iter%100==0:print('iter',iter,len(cache),round(monotonic()-st,3),flush=True)
    return None,maxit,len(cache),round(monotonic()-st,3)
def scan(A,mods=(8,9)):
    L=all_links()
    for a in A:
        g=L[a]
        C=[profile_table(len(g),r.bit_count(),mods).get(None,())for r in g]
        print(a,sum(degree(g)),run(g,C),flush=True)
if __name__=='__main__':scan(list(map(int,sys.argv[1:]))or [6,66,67,63,840,870,900,916,931])
