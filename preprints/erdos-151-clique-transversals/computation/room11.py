from sift67 import *
from itertools import combinations
def loadgroup(n,t,k):
    file=Path('sets%d-%d.json'%(n,t))
    if file.exists():
        L=list(map(tuple,json.load(file.open())))
    else:L=[g for g in readlinks(n) if sum(degree(g))==t]
    A=json.load(open('sift%d-%d-%d.json'%(n,t,k)))
    return L,{int(a):v for a,v in A.items()}
def lower(g,w):
    return tuple(max(0,z.bit_count()-4)for z in g)
def drop(g,w,K):
    return [tuple(a-int(i==j) for i,a in enumerate(w))for j,b in enumerate(lower(g,w)) if w[j]>b]
def relevant(g,L,W,case=0):
    # L = actual s(g) above baseline. W raw assignments
    k=L-367-sum(degree(g))
    if k<0:return []
    forms=W
    if forms:
        for r in range(sum(next(iter(forms)))-k):forms=set(z for w in forms for z in drop(g,w,k))
    result=[]
    for w in forms:
        if sum(w)>k or min(w)<0:continue
        if L==409 and sum((d+a>=4 and a<=2) for d,a in zip(degree(g),w))<8:continue
        if L==408 and sum((d+a>=3 and a<=2) for d,a in zip(degree(g),w))<7:continue
        result.append(w)
    return result
def dist(n,t,k):
    L,A=loadgroup(n,t,k)
    D=Counter()
    for j,X in A.items():
        g=L[j]
        W=set(decode(n,w)for w in X)
        # down-closed weakening of upper labels
        for kk in range(k,-1,-1):
            T=0
            for w in W:
                if n==11:
                    p=367+t+kk
                    if p==409 and sum((d+a>=4 and a<=2) for d,a in zip(degree(g),w))<8:continue
                    if p==408 and sum((d+a>=3 and a<=2) for d,a in zip(degree(g),w))<7:continue
                T+=1
            D[kk]+=T
            if kk==0:break
            W=set(z for w in W for z in drop(g,w,kk))
            if not W:break
    print(n,t,k,len(A),sum(map(len,A.values())),D,flush=True)
def stats(n,t,k,detail=0):
    L,A=loadgroup(n,t,k)
    C=Counter()
    for j,W in A.items():
        g=L[j]
        for x in W:
            w=decode(n,x)
            C[sum(d+z<4 for d,z in zip(degree(g),w)),sum(z>=3 for z in w)]+=1
    print(n,t,k,len(A),sum(map(len,A.values())),C,flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]:stats(*map(int,s.split(',')))
