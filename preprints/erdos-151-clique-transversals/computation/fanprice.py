from multi67 import *
import verify69 as p
from itertools import product
def permitted(g,M,T,avoid):
    # M independent centers. T incident edges retained.
    if avoid>=1 and T.bit_count()<2:return False
    if avoid>=2 and T.bit_count()<=M.bit_count():return False
    if avoid>=3 and T.bit_count()<5:return False
    return True
def prices(n,t,avoid=0):
    F={};loc={}
    for j,g in enumerate(y for y in readlinks(n) if (t<0 or sum(degree(y))==t)and sum(degree(y))<=3*n+(n==9)):
        d=degree(g)
        for z,M,T in options(g):
            if not permitted(g,M,T,avoid):continue
            K=tuple(sorted((d[i],(T&g[i]).bit_count())for i in bits(M)))
            if max(d for d,r in K)>5:continue
            if F.get(K,999)>z:
                F[K]=z;loc[K]=(j,M,T)
    return F,loc
def group(g):
    B=p.blocked(g);D=defaultdict(list)
    for i,e in enumerate(p.pairs(g)):
        a=B&p.col(14,i,0)
        D[min(a,a^B)].append(e)
    return [v for v in D.values()if len(v)>1]
def records(g,E):
    P=p.pairs(g)
    K=[p for p in P if p not in E]
    D=degree(g);X=set()
    for b in range(1<<len(K)):
        deg=[0]*9
        for x,y in E+[K[i]for i in bits(b)]:
            deg[x]+=1;deg[y]+=1
        X.add(tuple(sorted((d,k) for d,k in zip(D,deg)if k)))
    return X
def coeff(n):
    F=list(map(tuple,json.load(open("price%d.json"%n))))
    return {tuple(map(tuple,K)):v for K,v in F}
def solve(data,need):
    import numpy as np
    from scipy.optimize import linprog
    P=[(d,r)for d in range(2,6)for r in range(1,d+1)]
    def row(V,z=0):return [V.count(u)for u in P]+[z]
    A=[row(K)for K in data];b=list(data.values())
    A.extend([[-u for u in row(K,-1)]for K in need]);b.extend([0]*len(need))
    c=[0]*len(P)+[-1]
    sol=linprog(c,A,b,bounds=(0,20))
    return sol,P
def run(mode,levels,subset=range(14),trace=False):
    data={}
    for n in levels:
        for k,v in coeff(n).items():data[k]=min(data.get(k,999),v)
    L=[g for g in readlinks(9)if sum(degree(g))==28]
    avg=[];T=monotonic()
    for j in subset:
        g=L[j];C=group(g)
        if mode=='full':C=[sum(C,[])]
        scores=[]
        for e in C:
            u=records(g,e)
            r,P=solve(data,u)
            scores.append((round(-r.fun,5),e,tuple(round(y,3)for y in r.x)))
            if trace:
                print(j,e,-r.fun,dict(zip(P,r.x)),flush=True)
                for k,x in zip(list(data)+list(u),r.ineqlin.marginals):
                    if x<-1.e-9:print(round(x,3),k,data.get(k))
        print(j,[(r,e)for r,e,t in scores])
        avg.append(max(scores))
    print('scores',len(data),len(avg),min(t[0]for t in avg),round(monotonic()-T,2))
def save(n,avoid=0):
    t=monotonic()
    P,L=prices(n,-1,avoid)
    json.dump(list(P.items()),open("price%d.json"%(n*10+avoid),'w'))
    print(n,avoid,len(P),round(monotonic()-t,2),flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:save(*map(int,x.split(',')))
