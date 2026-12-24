"""View an external column through the link at each of its neighboring centers."""
from fans68 import *
from card68 import Formula
import sys
from itertools import product
def writes(g,w,m,pattern):
    # A maximum one-side selection, without using its row constraints beyond the counts.
    if m==9:u=[16 if x else 20 for x in w]
    else:u=[18 if x==1 else 16 if x else 20 for x in w]
    marks=pattern
    if m==8:
        span={i for a in marks for i in a}
        u=[18 if i in span else (16 if x else 20) for i,x in enumerate(w)]
    assert sum(u)==2*(388-274-4*m)
    return tuple(u)

def style(u,d,h):
    out=[]
    for p in range(6):
        for a in range(p,6):
            q=u-2*(p+a)
            if p>13-h or q<0 or a+q>12-d or q>[0,2,5,8,13,17][5-a]:continue
            if (u,p,a,q) not in [(20,5,5,0),(18,4,5,0),(16,4,4,0),(16,3,5,0),(16,3,4,2),(16,3,3,4),(16,2,2,8)]:continue
            if q==0:out.append((p,a-p,q,13-h-p))
    return out

def setup(g,w,prof,u,marks):
    F=Formula()
    n=9
    centers=range(9)
    L=defaultdict(list)
    rows={}
    Q=[[] for i in centers];A=[[] for i in centers];B=[[] for i in centers]
    sa=[style(u[i],g[i].bit_count(),w[i]+8) for i in centers]
    for Ls in sa:assert Ls
    maxA=[max(a for p,a,q,b in P) for P in sa]
    maxQ=[max(q for p,a,q,b in P) for P in sa]
    maxB=[max(b for p,a,q,b in P) for P in sa]
    for i in centers:
        for j in range(i):
            if maxB[i] and maxB[j] and not g[i]>>j&1:
                for t in range(min(maxB[i],maxB[j])):
                    xy=F.var();B[i].append(xy);B[j].append(xy)
                    rows[xy]=(0,(i,j))
    def can(S):
        return [j for j in centers if not (S>>j&1 or g[j]&S) and maxB[j]]
    def add(S,bare,ac,qs):
        item=F.var()
        for j in bare:B[j].append(item)
        for j in ac:A[j].append(item)
        for j in qs:Q[j].append(item)
        for j in bits(S):L[j,g[j]&S].append(item)
        rows[item]=(S,bare)
        return item
    top={}
    for x in centers:
        for K in range(1<<n):
            if K&~g[x]:continue
            top[x,K]=max((r.count(K) for r in prof[x]),default=0)
    for D in range(1,1<<n):
        k=D.bit_count()
        if k>4:continue
        cnt=min(top[x,D&g[x]] for x in bits(D))
        if not cnt:continue
        if k<=2:
            for j in can(D):
                if k==1:continue
                if k==1 and u[j]==18:continue
                for _ in range(min(cnt,maxB[j])):
                    add(D,[j],[j] if k==1 else [],[])
        hits=[x for x in bits(D) if g[x]&D]
        if not hits:continue
        ac=[];qs=[]
        if k==2:
            if any(u[x]==18 for x in hits) and tuple(hits) not in marks:continue
            ac=hits
        if k==3:
            if len(hits)==2: qs=hits
            else:ac=[x for x in hits if (g[x]&D).bit_count()==2]
        if any(maxA[x]==0 or u[x]==18 and k!=2 for x in ac):continue
        if any(maxQ[x]==0 for x in qs):continue
        for j in ac:cnt=min(cnt,maxA[j])
        for j in qs:cnt=min(cnt,maxQ[j])
        chain=[add(D,[],ac,qs) for _ in range(cnt)]
        for x,y in zip(chain,chain[1:]):F.clause(x,-y)
    for x in centers:
        for y,z in combinations(A[x],2):
            if rows[y][0]&rows[z][0]&g[x]: F.clause(-y,-z)
        a=F.thr(A[x],maxA[x]+1);b=F.thr(B[x],maxB[x]+1);q=F.thr(Q[x],maxQ[x]+1)
        F.cases([(a[i],-a[i+1],b[j],-b[j+1],q[l],-q[l+1]) for _,i,l,j in sa[x]])
    chosen=[]
    for x in centers:
        Lx={K:F.thr(L[j,K],top[j,K]+1) for j,K in top if j==x}
        codes={}
        for p in prof[x]:
            if any(len(L[x,t])<p.count(t) for t in p):continue
            key=F.var()
            for K,v in Lx.items():
                q=p.count(K)
                F.clause(-key,v[q])
                F.clause(-key,-v[q+1])
            codes[p]=key
        F.clause(*codes.values())
        chosen.append(codes)
    return F,rows,chosen

def run(m,direct,debug=False):
    g,w,low=base()
    prof=[images(g,w,x,low) for x in range(9)]
    if m==8:marks=[[(0,7),(2,8)],[(0,8),(3,7)],[(2,8),(3,7)]]
    if m==9:marks=[[]]
    for mark in marks:
        u=writes(g,w,m,mark)
        F,rows,keys=setup(g,w,prof,u,mark)
        if direct:direct(F,rows,keys,prof,g,w)
        t=F.solve('case68-%s'%m,20,False,True)
        if t is None:print(m,mark,'unsat',flush=True);continue
        if t is False:print(m,mark,'unknown',flush=True);continue
        C=[(tuple(bits(M)),B) for i,(M,B) in rows.items() if i in t]
        print(m,mark,u,len(C),C,flush=True)
        if debug:
            for x in range(9):print(x,[sorted({k for h,k in prof[x][p]}) for p,key in keys[x].items() if key in t])
if __name__=='__main__':
    for m in (8,9):run(m,None,True)
