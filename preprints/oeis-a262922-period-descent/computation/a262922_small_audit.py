"""Independent rational-arithmetic sweep for R=4..8.
No imports from the exploratory implementation or its data.
Run 'python a262922_small_audit.py'. Failure is an exception even with -O.
"""
from fractions import Fraction as Q
from math import gcd


def insist(cond, detail):
    if not cond:
        raise ValueError(detail)

def odd_part(t):
    t=abs(t)
    while t and t%2==0:
        t//=2
    return t

def two_part(t):
    insist(t!=0, t)
    return abs(t)//odd_part(t)

def deterministic(r, i, slope, y):
    """Ordinary or aligned update with fully known slope and virtual value."""
    if y==i*slope:
        insist(slope>0,(i,slope,y))
        return Q(0), Q(slope.numerator)
    binary=slope+y
    insist(binary.denominator%2==1,(i,slope,y))
    if i==-1:
        q=two_part(binary.numerator)
    else:
        q=gcd(binary.numerator,two_part(i+1))
    m=odd_part(gcd(i,y.numerator))
    g=m*q
    if g==1:
        return slope+1,y+i+r
    return slope/g,y/g

def after(r,i,c):
    slope,y=Q(0),Q(c)
    for j in range(i+1,501):
        if slope.denominator%1024==0 and y<=512*slope:
            return j
        slope,y=deterministic(r,j,slope,y)
    raise ValueError(('no escape',r,i,c))

def possible(r,i,y,even,scale):
    """Keep both parities of the quotient unless the 2-part is unsaturated."""
    m=odd_part(gcd(y.numerator,i))
    if i%2==0 or not even:
        if m!=1:
            yield y/m,even
        else:
            yield y+i+r, even if (i+r+1)%2==0 else not even
    else:
        if i==-1 and y==0:
            yield Q(0),False
            return
        t=2
        while (i+1)%t==0:
            z=y/(m*t)
            if scale%z.denominator:
                return
            yield z,False
            if (i+1)%(t*2):
                yield z,True
                return
            t*=2

def left(r):
    # More initial and terminal states than needed.
    S={(Q(y),e) for y in range(-500,1) for e in (False,True)}
    for i in range(-64,0):
        S={z for y,e in S for z in possible(r,i,y,e,1)}
    insist(all(y!=0 for y,_ in S),('unbounded past',r,S))
    # Last reset in [-160,-2].  When D_0 is odd we can stop
    # a candidate as soon as its denominator becomes even.
    V=set()
    paths=0
    for i in range(-160,-1):
        bound=6*odd_part(i)*two_part(i+1)
        for c in range(1,bound+1):
            paths+=1
            slope,y=Q(0),Q(c)
            for j in range(i+1,0):
                slope,y=deterministic(r,j,slope,y)
                if slope.denominator%2==0:
                    break
                if j>=-r-1 and y>0:
                    break
            else:
                if y==0:
                    V.add(slope.numerator)
    return paths,V

def right(r):
    # Superset at the first ordinary input; terminal test even ignores parity.
    signed={sgn*Q(2)**k for k in range(-9,21) for sgn in (-1,1)}
    S={(y+b,e) for y in signed for b in (0,r) for e in (False,True)}
    rows=0
    candidates=set()
    for i in range(1,257):
        if not S:
            return i,rows,candidates
        rows+=len(S)
        for y,_ in S:
            if 0<y<=6*i:
                candidates.add((i,(y/i).numerator))
        S={z for y,e in S for z in possible(r,i,y,e,512)}
    insist(not S, ('live paths', r,len(S)))
    return 257,rows,candidates

def run(r):
    paths,V=left(r)
    print('left',r,paths,sorted(V),flush=True)
    end,n,F=right(r)
    F.update((0,c) for c in V)
    print('right',r,end,n,len(F),flush=True)
    last=max((after(r,i,c) for i,c in F),default=0)
    print('verified',r,'last position',last,flush=True)

if __name__=='__main__':
    for r in range(4,9):
        run(r)
