"""Finite field tests for the bilinear interpolation argument. Python 3.10+."""
from random import Random
import json
def reduce_rows(M,p):
    pivs={}
    for row in M:
        a=[x%p for x in row]
        for j,u in pivs.items():
            v=a[j]
            if v:a=[(x-v*y)%p for x,y in zip(a,u)]
        if any(a):
            k=next(j for j,x in enumerate(a) if x)
            s=pow(a[k],-1,p)
            pivs[k]=[x*s%p for x in a]
    return pivs
def nullspace(M,p):
    n=len(M[0])
    pivs=reduce_rows(M,p)
    for i in range(n):
        if i in pivs:continue
        u=[int(i==j) for j in range(n)]
        for k,a in reversed(list(pivs.items())):
            u[k]=-sum(x*y for x,y in zip(a,u))%p
        assert all(sum(x*y for x,y in zip(v,u))%p==0 for v in M)
        yield u
def unit(n,i):return [int(j==i) for j in range(n)]
def kron(x,y):return [a*b for a in x for b in y]
def compute(b,h,seed,p=1009,detail=False):
    r=2*b-1-h
    w=3*b-r
    rng=Random(seed)
    def vector(n):return [rng.randrange(p) for _ in range(n)]
    X=[vector(3) for _ in range(r)]
    Y=[vector(b) for _ in range(r)]
    base=[kron(x,y)for x,y in zip(X,Y)]
    assert len(reduce_rows(base,p))==r
    L=[]
    dims=[]
    for x,y in zip(X,Y):
        M=base+[kron(x,unit(b,i)) for i in range(b)]+[kron(unit(3,i),y) for i in range(3)]
        l=list(nullspace(M,p))
        assert len(l)==h
        L.append(l)
        if detail!="basis":dims.append(len(reduce_rows(sum(L,[]),p)))
    return dict(b=b,h=h,r=r,w=w,seed=seed,p=p,dims=dims,**(dict(X=X,Y=Y,L=L) if detail else {}))
def sizes(b,c):
    r=(3*b*c+b+c)//(b+c+1)
    h=2*b-1-r
    s=r-c
    w=3*b-r
    return r,h,w,s
def remaining(B):
    for b in range(5,B+1):
        for c in range(b+2+(b%2),2*b-2):
            r,h,w,s=sizes(b,c)
            assert 0<=h and 0<s and r*h<=s*w
            if h and s*(w//h)<r:
                yield (b,c,r,h,w,s,w%h,r-s*(w//h),s*w-r*h)
def initial():
    records=[]
    for b,h,want in [(4,1,[1,2,3,4,5,6]),(5,1,[1,2,3,4,5,6,7,7]),(5,2,[2,4,6,7,8,8,8])]:
        a=compute(b,h,104,1009,True)
        assert a['dims']==want
        records.append(a)
    sizes_test=[]
    for n in [12,20,40,100,300,1000]:
        m=sum(max(0,b-4-(b%2)) for b in range(5,n+1))
        allx=list(remaining(n))
        for b,c,r,h,w,s,u,v,t in allx:
            assert b<3*h*(h+1)-h and u*s>=v*h
        sizes_test.append(dict(b_max=n,all=m,proved_by_grouping=m-len(allx),left=len(allx)))
    assert all(p%k for p in [1009] for k in range(2,32))
    return dict(examples=records,coverage=sizes_test)
if __name__=='__main__':
    print(json.dumps(initial(),indent=2))
