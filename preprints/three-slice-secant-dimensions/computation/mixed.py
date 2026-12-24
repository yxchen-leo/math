"""Schur complements for the non-integral group sizes in three-slice formats."""
from bilinear import *
import sys
from pathlib import Path
def inner(x,y,p):return sum(a*b for a,b in zip(x,y))%p
def cert(b,c,seed=104,p=1009,direct=False):
    r,h,w,s=sizes(b,c)
    a,g=divmod(w,h)
    d=r-a*s
    assert 1<=d<s and 0<g<h and d*h<=g*s
    data=compute(b,h,seed,p,'basis')
    base=[kron(x,y) for x,y in zip(data['X'],data['Y'])]
    piv=reduce_rows(base,p)
    free=[j for j in range(3*b)if j not in piv]
    assert len(free)==w
    # Restriction to these free coordinates is an isomorphism on W.
    L=[[[v[j]for j in free] for v in l] for l in data['L']]
    rng=Random(2*seed+1)
    U=[unit(s,t%s)for t in range(s*a)]+[[rng.randrange(p)for _ in range(s)] for _ in range(d)]
    extras=L[s*a:]
    residual=[[] for _ in range(d*h)]
    for j in range(s):
        M=sum([L[j+s*k]for k in range(a)],[])
        Z=list(nullspace(M,p))
        assert len(Z)==g
        for i,l in enumerate(extras):
            for t,v in enumerate(l):
                residual[i*h+t]+=[U[s*a+i][j]*inner(v,y,p)%p for y in Z]
    rank=len(reduce_rows(residual,p))
    if direct:
        mat=[kron(u,v)for u,l in zip(U,L)for v in l]
        assert len(reduce_rows(mat,p))==rank+s*a*h
    assert rank==d*h
    return dict(b=b,c=c,r=r,h=h,w=w,s=s,seed=seed,p=p,core=a,extra=d,reduced_rows=rank,reduced_cols=s*g,rank=rank+s*a*h,direct=direct)
def run(n):
    for b,c,*_ in remaining(n):
        for seed in range(104,141):
            try:q=cert(b,c,seed,direct=b<=20)
            except AssertionError:continue
            yield q
            break
        else:raise ValueError((b,c))
if __name__=='__main__':
    for a in run(int(sys.argv[1]) if len(sys.argv)>1 else 30):print(json.dumps(a),flush=True)
