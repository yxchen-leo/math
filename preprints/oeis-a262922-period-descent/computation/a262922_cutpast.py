from a262922_small_proof import *
def cap(k):
    return max(6*odd(j)*two(j-1)//(1<<((j-1-k)//4)) for j in range(k+1,161))
def ok(r,k,hi):
    S={(y,p) for y in range(1-6*(k+7),hi+1) for p in (0,1)}
    c=0
    for i in range(-k,-1):
        c+=len(S)
        S=propagate(r,i,S,1)
    return ((0,0) not in S and (1-r,1) not in S),c,len(S)
def possible(r,j):
    S={(c,c%2) for c in range(1,1+6*odd(j)*two(j-1))}
    k=0
    for i in range(1-j,-1):
        k+=len(S)
        S=propagate(r,i,S,1)
        if not S:break
    return (0,0) in S or (1-r,1) in S,k
for r in range(4,9):
    oklist=[]
    for k in range(4,80):
        y,c,l=ok(r,k,cap(k))
        if y:oklist.append((c+20*sum(6*odd(j)*two(j-1) for j in range(2,k+1)),k,cap(k),c,l))
    print(r,'best',sorted(oklist)[:4],flush=True)
    t=sorted(oklist)[0][1] if oklist else 160
    print('reeval',[(j,c) for j in range(2,t+1) if (c:=possible(r,j))[0]],flush=True)
