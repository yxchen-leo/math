"""Finite part for the two-term Rogers problem, for the mixed signature case.
Python 3.10+ and python-flint 0.9.0. No floating point decisions.
"""
from math import comb
from functools import cache
from itertools import product
from time import monotonic
import sys

if not __debug__:
    raise RuntimeError("All assertions are required.")

def span(i,j):
    return max(abs(i),abs(j),abs(i+j))

def arrays(B=47,resonant=True):
    """Enumerate both rows before identifying simultaneous reflection."""
    R=[(i,j,span(i,j)) for i,j in product(range(-B,B+1),repeat=2)
       if max(i,j)>0 and span(i,j)<=B and (not resonant or (i-j)%6 in (1,5))]
    for a,b,k in R:
        for c,d,l in R:
            if (a,b,c,d)>(d,c,b,a) or (resonant and (a-b+c-d)%6):continue
            m=b*c-a*d
            if m<3 or m>=8*B:continue
            H=max(k,l,span(a-c,b-d))
            if H>B or m>=8*H:continue
            yield (a,b,c,d),m,H

@cache
def term(i,j):
    return T**i*(1-T)**j

def cleared(row):
    a,b,c,d=row
    u,v=-min(a,c,0),-min(b,d,0)
    return term(a+u,b+v)+term(c+u,d+v)-term(u,v)

def norm6(p):
    # Evaluate p at the root of R^2=R-1.
    a=b=0
    for v in reversed(p.coeffs()): a,b=int(v)-b,a+b
    return a*a+a*b+b*b

def classify(row,p,m):
    for bits in (64,128,256,512):
        with ctx.workprec(bits):
            roots=p.complex_roots()
            assert len(roots)==p.degree() and all(k==1 for w,k in roots)
            if any(not (w.imag.is_zero() or w.imag>0 or w.imag<0) for w,k in roots):
                continue
            if any(w.imag.is_zero() and (w.real.contains(0) or w.real.contains(1)) for w,k in roots):
                continue
            if not any(w.imag.is_zero() and w.real>0 and w.real<1 for w,k in roots):
                return 'outside'
            nonreal=[w for w,k in roots if w.imag>0]
            if not nonreal:return 'real'
            for w in nonreal:
                # D(w) is measured directly in the upper half-plane.
                r=w.polylog(2).imag+(1-w).arg()*abs(w).log()
                if m*r>arb(51)/50:return 'large'
            for w in nonreal:
                z=w**row[0]*(1-w)**row[1]
                if not(z.imag>0 or z.imag<0):continue
                r=w.polylog(2).imag+(1-w).arg()*abs(w).log()
                s=z.polylog(2).imag+(1-z).arg()*abs(z).log()
                if not (m*r+s).contains(0):return 'nonzero'
    raise RuntimeError((row,p,m,'not separated'))

def verify(B=47):
    from collections import Counter
    global T,ctx,arb
    from flint import fmpz_poly,ctx,arb
    T=fmpz_poly([0,1])
    F=T*T-T+1
    counts=Counter()
    real=[]
    start=monotonic()
    for row,m,H in arrays(B):
        counts['arrays']+=1
        g=cleared(row)
        assert g and norm6(g)==0
        g,r=divmod(g,F)
        assert not r and g
        while norm6(g)==0:
            g,r=divmod(g,F)
            assert not r and g
        N=norm6(g)
        if N<10:
            counts['small']+=1
            continue
        if counts['arrays']%5000==0:
            print(counts['arrays'],dict(counts),round(monotonic()-start,1),flush=True)
        unit,factors=g.factor()
        # FLINT factors in Z[X]. Recompose the product independently.
        prod=fmpz_poly([unit])
        for p,k in factors:prod*=p**k
        assert prod==g
        for p,k in factors:
            d=p.degree()
            if d<4 or p[d]!=1 or abs(p[0])!=1 or abs(p(1))!=1:continue
            counts['degree>=4']+=1
            n=norm6(p)
            assert n>0 and N%n==0
            # Each conjugate contributes strictly more than sqrt(3).
            if n*n<=3**d:
                counts['norm']+=1
                continue
            result=classify(row,p,m)
            counts[result]+=1
            if result=='real':real.append((row,p))
    print('summary',B,dict(counts),round(monotonic()-start,2),'s',flush=True)
    assert not real,real[:3]
    return counts

if __name__=='__main__':
    verify(*map(int,sys.argv[1:]))
