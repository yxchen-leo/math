"""Direct finite-field checks of the explicit 3 x (2k+1) x (2k+2) construction."""
import json,sys
from pathlib import Path
def points(k):
    assert k>=2
    u=[1,1,1]
    def vec(A):return {i:v for i,v in enumerate(A) if v!=0}
    for t in range(k):
        a=2*t
        for j in range(3):
            x=vec([t+(p==j) for p in range(3)])
            y={a+j:1}if j<2 else{a:1,a+1:1}
            z=dict(y)
            if j==2:z[2*k]=1
            yield x,y,z
    for x in (u, [0,1,2]):
        yield vec(x),{2*k:1},{2*k+1:1}
def basis(n):
    for u in range(n):yield {u:1}
def columns(k):
    d=(3,2*k+1,2*k+2)
    for pt in points(k):
        assert all(0<=i<n and 0<v<=k for row,n in zip(pt,d)for i,v in row.items())
        for axis,dim in enumerate(d):
            for e in basis(dim):
                a,b,c=[e if i==axis else s for i,s in enumerate(pt)]
                yield {(i*d[1]+j)*d[2]+l:x*y*z for i,x in a.items()for j,y in b.items()for l,z in c.items()}
def rank(k,p=1009):
    assert 6*k+3<p and all(p%i for i in range(2,int(p**.5)+1))
    pivots={}
    for col in columns(k):
        while col:
            i=min(col)
            c=col[i]
            if i not in pivots:
                inv=pow(c,-1,p)
                pivots[i]={j:y*inv%p for j,y in col.items() if y%p}
                break
            for j,y in pivots[i].items():
                a=(col.get(j,0)-c*y)%p
                if a:col[j]=a
                else:col.pop(j,None)
    n=3*(2*k+1)*(2*k+2)
    assert len(pivots)==n and len(list(points(k)))==3*k+2
    return dict(k=k,prime=p,points=3*k+2,rank=len(pivots),dimension=n)
if __name__=='__main__':
    data=[rank(i) for i in range(2,17)]
    print(json.dumps(data,indent=2))
