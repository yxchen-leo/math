"""Exact checks of rational-function identities. No transcendence claim."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod
from pathlib import Path
import json,sys


def det(row):
    X=[list(map(Q,r)) for r in row]
    z=Q(1)
    for j in range(len(X)):
        k=next((i for i in range(j,len(X)) if X[i][j]),None)
        if k is None:return Q(0)
        if k!=j:
            X[k],X[j]=X[j],X[k]
            z=-z
        t=X[j][j]
        z*=t
        for i in range(j+1,len(X)):
            f=X[i][j]/t
            for m in range(j+1,len(X)):
                X[i][m]-=f*X[j][m]
    return z


def one(k):
    n=k+1
    c=[Q(i,i+1) for i in range(1,n+1)]
    coeff={}
    for bit in product([0,1],repeat=n):
        rows=[[x**j if flag else -(x**(k-j)) for j in range(n)]
              for x,flag in zip(c,bit)]
        y=[x if flag else 1/x for x,flag in zip(c,bit)]
        scale=prod(-x**k for x,flag in zip(c,bit) if not flag)
        v=prod(b-a for a,b in combinations(y,2))
        z=det(rows)
        assert z!=0 and z==scale*v
        coeff[bit]=z
    # Multiple real specializations of the rational identities.
    for seed in range(1,5):
        sym=[Q(1)]+[Q(0)]*k
        points=[Q(2*i+seed,3*i+7) for i in range(1,n)]
        for v in points:
            for j in range(k,0,-1):
                sym[j]+=v*sym[j-1]
        U=[prod((t+x)/(1+x*t) for t in points) for x in c]
        rows=[[x**j*u-x**(k-j) for j in range(n)] for x,u in zip(c,U)]
        assert all(sum(a*b for a,b in zip(r,sym))==0 for r in rows)
        assert not det(rows)
        assert sum(z*prod(u for u,f in zip(U,b) if f) for b,z in coeff.items())==0
    # Residues of d log R_j: after multiplying by (z+c_l), specialize z=-c_l.
    # d log R_j = (1-c_j^2) / ((z+c_j)(1+c_j z)).
    res=[[(1-x*x)/(1-x*y) if x==y else Q(0) for y in c] for x in c]
    assert det(res)==1
    assert all(v==(i==j) for i,r in enumerate(res) for j,v in enumerate(r))
    extra={}
    if k==2:
        assert [[(i+1)**2,(i+1)*i,i*i] for i in range(1,n+1)]==[[4,2,1],[9,6,4],[16,12,9]]
        extra['d4_coefficients']={''.join(map(str,b)):str(z*4*9*16) for b,z in coeff.items()}
    return dict(d=k+2,terms=len(coeff),substitutions=4,residues=n*n,**extra)


if __name__=='__main__':
    rows=[one(k) for k in range(1,8)]
    f=Path(__file__).resolve().parent/'核验'/'audit_gelfond.json'
    if '--write' in sys.argv:
        f.write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8',newline='\n')
    else:assert rows==json.loads(f.read_bytes())
    print('OK',sum(x['terms'] for x in rows),sum(x['residues'] for x in rows),
          rows[1]['d4_coefficients'])
