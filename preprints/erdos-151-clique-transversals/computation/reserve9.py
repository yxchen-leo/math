from pairs9 import *
from collections import defaultdict
@cache
def bench(g,t,e):
    B=[Y for v,Y in cols(g,t,e)if sum(v)==e]
    return (len(B),ints(j for Y in B for j in Y))
def cover(g,X,t,R):
    L.setup(len(g),ints(g),5,t)
    L.first(ints(X))
    n,B=bench(g,t,R)
    z=(ct.c_int*n)()
    if not n:return 99
    L.costs_ys(n,B,4,z)
    return min(5,min(z))
def cost(g,X,v,C,r,p=2):
    A=[0]*(r+1)
    for t in sorted(set(v),reverse=True):
        if t<4:continue
        N=v.count(t)-(t==5)
        w=[]
        for space in range(min(p-1,r)+1):
            w.append(cover(g,X,t,C[t-1]+space))
            if not w[-1]:break
        if r>=len(w):w.append(0)
        for _ in range(N):A=[min(A[b-k]+w[k] for k in range(min(b+1,len(w))))for b in range(len(A))]
    return A
def test(m,j,level=0,top=2):
    g,d,C,v=cases(m)[j]
    r=4*m-d-sum(C[t-1] for t in v)-level
    if r<0:return
    T=monotonic()
    S=Counter();surv=[]
    for e,X in cols(g,5,C[4]+level):
        if sum(e)!=C[4]+level:continue
        Q=cost(g,X,v,C,r,top)
        cap=20-sum(map(int.bit_count,X))
        S[Q[-1]-cap]+=1
        if Q[-1]<=cap:surv.append((X,Q))
    print(m,j,level,r,len(surv),S,surv[:1],round(monotonic()-T,2),flush=True)
if __name__=='__main__':
 for m,n in [(8,14),(9,2)]:
    for j in range(n):test(m,j)

def actual(g,e):
    S=set()
    for vec,W in cols(g,5,e+1):
        if sum(vec)==e+1:
            S.add(W)
            continue
        if sum(vec)!=e:continue
        for i in range(len(g)):
            if vec[i]+g[i].bit_count()>=4:continue
            for j,z in enumerate(W):
                if z>>i&1 or z.bit_count()>=4:continue
                if z&g[i]:continue
                new=W[:j]+(z|1<<i,)+W[j+1:]
                S.add(tuple(sorted(new,key=lambda v:(-v.bit_count(),v))))
    return S
def test1(m,j):
    g,d,C,v=cases(m)[j]
    r=4*m-d-sum(C[t-1] for t in v)-1
    if r<2:return []
    T=monotonic()
    S=Counter();surv=[]
    A=actual(g,C[4])
    for X in A:
        Q=cost(g,X,v,C,r)
        cap=20-sum(map(int.bit_count,X))
        S[Q[-1]-cap]+=1
        if Q[-1]<=cap:surv.append((X,Q))
    print(m,j,1,r,len(A),len(surv),S,surv[:1],round(monotonic()-T,2),flush=True)
    return surv
