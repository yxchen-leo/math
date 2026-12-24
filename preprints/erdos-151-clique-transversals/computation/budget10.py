from quick10 import *
from links import independent
@cache
def kinds(n=10):
    return tuple(a for a in all_links(n) if sum(degree(a))==3*len(a))
def localbudget(L):
    B=defaultdict(lambda:90)
    # possible active vertex costs, given incoming d, s fixed neighbors, q other retained in the central link.
    for g in L:
        h=len(g);F=universe(g)
        for Y in range(1,F):
            if Y.bit_count()<2:continue
            p=3*Y.bit_count()-sum((g[x]&Y).bit_count()for x in bits(Y))
            leaves=sum(1<<i for i in bits(Y) if (g[i]&Y).bit_count()<2)
            if p<0:raise ValueError(g,Y,p)
            for i in bits(F^Y):
                c=g[i].bit_count()
                A=g[i]&Y
                if leaves&~A:continue
                l=leaves.bit_count()
                k=A.bit_count()
                for f in range(l,min(3,k)+1):
                    if f==0:
                        if Y.bit_count()<8 or not cut(g,F^Y):continue
                    if f==1 and (Y.bit_count()<5 or not any(odd(g,z,F^Y) for z in bits(A))):continue
                    B[c,f,k]=min(B[c,f,k],p)
    return dict(B)
def admissible(g,F,B,out=False,hero=0):
    # Find a contradiction via the possible vertices with incident edges in the link
    # Enumerate subfamilies of the fixed edges, then edges of g retained by the witness.
    n=len(g)
    E=edges(g)
    rr=degree(g)
    for k in range(2,len(F)+1):
        for U in combinations(F,k):
            allowed=6*k-6
            m=cover(U)
            loc=tuple(sum(i in e for e in U) for i in range(n))
            other=[(i,j)for i,j in E if (i,j) not in F]
            wc=[B.get((r,f,t),90) for r,f,t in zip(rr,loc,loc)]
            shifts=[]
            rem=[0]*n
            K=[]
            lower=[]
            for i in range(n):
                p,q=rr[i],loc[i]
                a=[0 if j==0 and not q else B.get((p,q,j),90) for j in range(p+1)]
                K.append(a)
                lower.append([[min(a[x:y+1]) if y>=x else 99 for y in range(p+1)]for x in range(p+1)])
            for i,j in other:rem[i]+=1;rem[j]+=1
            used=list(loc)
            chosen=list(U)
            cost=[lower[i][d][d+rem[i]] for i,d in enumerate(used)]
            def explore(start,total):
                if total>allowed:return None
                if start==len(other):return tuple(chosen),tuple(cost),total,allowed
                i,j=other[start]
                base=total-cost[i]-cost[j]
                oi,oj=cost[i],cost[j]
                rem[i]-=1;rem[j]-=1
                for s in (0,1):
                    if s and not (used[i] or used[j]):pass
                    if s:chosen.append((i,j))
                    used[i]+=s;used[j]+=s
                    a,b=used[i],used[j]
                    cost[i]=lower[i][a][a+rem[i]]
                    cost[j]=lower[j][b][b+rem[j]]
                    res=explore(start+1,base+cost[i]+cost[j])
                    if res:return res
                    used[i]-=s;used[j]-=s
                    if s:chosen.pop()
                cost[i],cost[j]=oi,oj
                rem[i]+=1;rem[j]+=1
                return None
            out=explore(0,sum(cost))
            if out:return U,out
    return None
def run():
    L=all_links()
    S=[a for a,g in enumerate(L) if sum(degree(g))==3*len(g)]
    while S:
        B=localbudget([L[a]for a in S])
        print('types',len(S),sorted(B.items()),flush=True)
        T=[]
        for a in S:
            g=L[a]
            for F,*_ in sorted(cuts(g),key=lambda t:len(t[0])):
                if not admissible(g,F,B):break
            else:T.append(a)
        print('alive',len(T),T[:12],flush=True)
        if T==S:break
        S=T
if __name__=='__main__':run()
