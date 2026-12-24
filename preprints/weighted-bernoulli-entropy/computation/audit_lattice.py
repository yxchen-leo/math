"""Check the coefficient in the entropy expansion. Probability numerators and
their first two marked moments are exact. Final logs and sums are floating point.
These examples are diagnostics and are not used in the proof.
"""
from math import fsum, log, e, pi
from pathlib import Path
from itertools import product
from collections import Counter
import sys,json


def packed(w,a,b):
    m=len(w)
    base=b**m
    cells=(base*(m+1)**2).bit_length()//8+1
    size=cells*(sum(w)+1)
    P,G,F=1,0,0
    for z in w:
        j=8*z*cells
        F=(b-a)*F+((a*(F+2*G))<<j)
        G=(b-a)*G+((a*(G+P))<<j)
        P=(b-a)*P+((a*P)<<j)
    raw=[memoryview(x.to_bytes(size,'little')) for x in (P,G,F)]
    for j in range(0,size,cells):
        yield tuple(int.from_bytes(X[j:j+cells],'little') for X in raw)


def small(w,a,b):
    P,G,F=Counter(),Counter(),Counter()
    for z in product((0,1),repeat=len(w)):
        s=sum(x*y for x,y in zip(w,z))
        k=sum(z)
        v=a**k*(b-a)**(len(w)-k)
        P[s]+=v
        G[s]+=k*v
        F[s]+=k*(k-1)*v
    assert list(packed(w,a,b))==[(P[k],G[k],F[k]) for k in range(sum(w)+1)]


def exact_inputs(w,a,b):
    m=len(w)
    base=b**m
    value,curv=[],[]
    s0=s1=s2=0
    for P,G,F in packed(w,a,b):
        if not P:continue
        # Derivatives multiplied by u and u^2. Clear denominators first.
        D=b*G-a*m*P
        E=b*b*F-2*(m-1)*a*b*G+m*(m-1)*a*a*P
        s0+=P
        s1+=D
        s2+=E
        h=log(P)-log(base)
        value.append(-(P/base)*h)
        curv.append((E/(b*b*base))*h+D*D/(P*base*b*b))
    assert s0==base and s1==s2==0
    return fsum(value),fsum(curv)


def model(w,a,b):
    m=len(w)
    p=a/b
    u=p*(1-p)
    h,c=exact_inputs(w,a,b)
    A2=sum(t*t for t in w)
    A3=sum(t**3 for t in w)
    l=A3*A3/A2**3
    h0=.5*log(2*pi*e*u*A2)
    c0=.5-u
    h1=h0-l*(1/u-4)/12
    c1=c0+l*(1/u-3)/6
    assert c>0
    return dict(m=m,p=f'{a}/{b}',entropy=h,curvature=c,correction=c1-c0,
                residual_u2m2=(m*u)**2*(c-c1),residual_entropy_u2m2=(m*u)**2*(h-h1))


def main():
    root=Path(__file__).resolve().parent/'data'/'audit_lattice.json'
    for w in [[1,1,2,2,5],[1,4,9,16,25],[4,6,8,2,2,2,1,1,1]]:
        for a,b in [(1,2),(1,5),(3,7)]:small(w,a,b)
    rows=[]
    for j,N in [(0,[32,64,128,256]),(1,[16,32,64,128]),(2,[12,24,48]),(3,[8,16,24])]:
        for m in N:
            w=[k**j for k in range(1,m+1)]
            for a,b in [(1,2),(1,5)]:
                rows.append(dict(degree=j,**model(w,a,b)))
    if '--write' in sys.argv:
        root.write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        data=json.loads(root.read_bytes())
        assert len(rows)==len(data)
        for x,y in zip(rows,data):
            assert set(x)==set(y)
            for k,t in x.items():
                if isinstance(t,float):assert abs(t-y[k])<1e-7,(k,x,y)
                else:assert t==y[k]
    print('OK',len(rows),'coefficient checks, 9 subset comparisons')
    for r in rows:
        if r['degree']==1:
            print(r['p'],r['m'],round(r['curvature'],10),round(r['correction'],10),
                  round(r['residual_u2m2'],6))


if __name__=='__main__':main()
