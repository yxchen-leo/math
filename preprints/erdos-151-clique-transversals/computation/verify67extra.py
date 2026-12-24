"""Order 67, ten-element extensions at potential 398."""
from verify67ten397 import *
@cache
def mats(g,X,Y):
    allowed=[]
    for M in sorted(pairmat(g,X,Y),key=lambda r:sum(a.bit_count()for a in r)):
        if not any(all(not a&~b for a,b in zip(N,M))for N in allowed):allowed.append(M)
    return allowed
@cache
def exact(g,it):
    n=len(it)
    H=[tuple(3-y.bit_count()for y in X)for X in it]
    A={}
    for i,j in combinations(range(n),2):
        L=[(r,transpose(r),load(r),load(transpose(r))) for r in mats(g,it[i],it[j])]
        if not L:return False
        A[i,j]=L
    E={}
    def plan():
        if not A:return True
        B=None
        Q={}
        for (i,j),L in A.items():
            M=[]
            for v,w,l,t in L:
                if any(a>b for a,b in zip(l,H[i]))or any(a>b for a,b in zip(t,H[j])):continue
                if any(E[i,k][x]&E[j,k][y] for k in range(n)if (i,k)in E and (j,k)in E for x,h in enumerate(v)for y in bits(h)):continue
                M.append((v,w,l,t))
            if not M:return False
            if B==None or len(M)<len(Q[B]):B=(i,j)
            Q[i,j]=M
        i,j=B
        old=A.pop(B)
        h,k=H[i],H[j]
        for v,w,l,t in Q[B]:
            H[i]=sub(h,l);H[j]=sub(k,t)
            E[i,j]=v;E[j,i]=w
            if plan():return True
            del E[i,j];del E[j,i]
        A[B]=old;H[i]=h;H[j]=k
        return False
    return plan()

def check(g,b):
    m=len(g);r=m-4
    margin=m*3-sum(map(int.bit_count,g))-b*r
    if margin<0:return
    k=1 if (m,margin)==(5,4) else 0
    V=sorted((sum(v)-r,v,X)for v,X in enumeratecolumns(g,3,4,r+k))
    cap=tuple(3-i.bit_count()for i in g)
    print(m,g,b,margin,len(V),flush=True)
    @cache
    def legal(M):
        if any(not fit(g,X,M[:j]+M[j+1:]) for j,X in enumerate(M)):return False
        if len(M)>=3 and not exact(g,M):return False
        return True
    stats=Counter()
    def rec(M,budget,start,h):
        if budget >= (b-len(M))*(k+1):
            stats['survive']+=1
            if stats['survive']==1:print('survive',M,budget,flush=True)
            return
        for j in range(start,len(V)):
            cost,v,X=V[j]
            if cost>budget:break
            z=sub(h,v)
            if min(z)<0:continue
            N=M+(X,)
            if not legal(N):continue
            stats[len(N)]+=1
            rec(N,budget-cost,j,z)
    rec((),margin,0,cap)
    print('joint',g,stats,flush=True)
    assert not stats['survive']
def main():
    for a in range(5):
        for g in range(a+1):
            for q in range(1+min(12-a,[12,8,5,2,0][a])):
                d=a-g+q
                V=[g+[0,1,1,2,2,2,3][k]for k in [d//2,(d+1)//2]]
                delta=sum([0,4,5,6,8][i]for i in V)-(2*(a+g)+q)
                assert delta>=0
                if (g,a,q)not in [(3,4,0),(4,4,0)]:assert delta>=V.count(4)
    for m in range(5,9):
        total=0
        for g in small_graphs(m,3):
            D=sum(map(int.bit_count,g))
            C=costs(g,3)
            if 304+4*m+cap(3,C,3*m-D)[0]<398:continue
            assert m in (5,6)
            total+=1
            b=(7 if m==5 else 5)
            assert D+b*(m-4)<=3*m
            check(g,b)
        print("checked",m,total,flush=True)
        assert total=={5:7,6:2,7:0,8:0}[m]
    print("complete")
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required.")
    main()
