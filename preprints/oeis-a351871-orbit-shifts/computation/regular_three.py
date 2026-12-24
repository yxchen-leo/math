"""Independent arithmetic check of the low regular gcd obstruction.
The Lean development uses natural and integer arithmetic throughout.
Here forward slope matrices are evaluated over fractions as a cross-check.
Run python -B regular_three.py (requires low_alphabet.py).
"""
from fractions import Fraction
from itertools import product
from math import gcd
from collections import Counter

from low_alphabet import triples


def moves():
    """EO states at the beginning of an odd-odd pair of letters."""
    E = {}
    G = triples()
    for s, continuation in G.items():
        final = set()
        for m,n in product((1,3),repeat=2):
            states = {s}
            for g in m,n:
                states = {(v,z) for u,v in states for z in range(3)
                          if gcd(u,v,3)==gcd(g,3) and (g*z-g*g-u-v)%3==0}
            if states:
                final.add((m,n))
        E[s] = [(p,None) for p in sorted(final)]+[(w,(x,y)) for x,y,w in continuation]
    return E


def forward(w,x=1,y=0):
    for g in w:
        x,y = y,Fraction(x+y,g)
    return x,y


def pay(p,x,y):
    return p[0]*x+p[1]*y


def back(w,x=0,y=0,*,linear=False):
    for g in reversed(w):
        x,y = g*y-x-(0 if linear else g*g),x
    return x,y


E = moves()
fee = {s:(36,72) for s in E}
fee.update({(0,0):(4,14),(1,0):(18,29),(1,1):(36,60),(2,0):(12,24)})


def fees():
    for s,A in E.items():
        assert fee[s][0]>=4 and fee[s][1]>=14
        for w,t in A:
            for i in (0,1):
                a,b = forward(w,1-i,i)
                assert fee[s][i] <= pay(fee.get(t,(0,36)),a,b)


def heads():
    def visit(v,s):
        if pay(fee[s],*forward(v)) >= 162:
            return
        assert len(v) < 40
        for w,t in E[s]:
            if len(v)==1 and w[0]!=1:
                continue
            if t is None:
                yield v+w
            else:
                yield from visit(v+w,t)
    yield ()
    for s in E:
        yield from visit((2,),s)


def tails(v):
    def high(w,m,limit):
        for r in (1,2):
            u=v+(2,)*r+w
            if pay(m,*forward(u))<limit:
                return False
            assert pay(m,*forward(u,0,1))>0
        return True

    def visit(w,s):
        if high(w,fee[s],36):
            return
        assert len(w)<33
        for p,t in E[s]:
            if t is None:
                if not high(w+p,(0,1),1):
                    yield w+p
            else:
                yield from visit(w+p,t)
    if not high((),(0,1),1):
        yield ()
    for s in E:
        yield from visit((),s)


def verify(v,w,stats):
    p,q = back(v,1,1,linear=True)
    u,t = back(w)
    S,T = u+2*t, 3*(u-t)+4
    X,Y = back(v)
    i,j = back(v,3*S-8,3*S+4,linear=True)
    i += 9*X
    j += 9*Y
    h,k = back(v,2*T,-T,linear=True)
    assert max(abs(i),abs(j))<=20_000_000_000
    assert max(abs(p),abs(q))<=100_000_000
    assert h*(h+4*k)<0
    assert p*q
    for d in range(1,16):
        n,r = divmod(q*i+9*p*d,12*p*q)
        assert r or n<80
    for r in range(1,80):
        word = v+(2,)*r+w
        x,y = back(word)
        assert 9*x == i-12*r*p+(-2)**r*h
        assert 9*y == j-12*r*q+(-2)**r*k
        stats['run'] += 1
        if x>=0:
            continue
        assert 0<=25+y and -4*x<=25*(25+y)
        for d in range(1,25):
            b,m = divmod(-x,d)
            e = y+d
            if m or not b<e<4*b:
                continue
            stats['inverse'] += 1
            if (q*b-p)%(2**r)==0:
                stats['congruence'] += 1
            a,c = forward(word,b,1)
            # Each forward step is reversible using an integer matrix.
            assert a.denominator!=1 or c.denominator!=1,(v,w,r,b,e,d,a,c)


def main():
    fees()
    H = set(heads())
    P = {(v,w) for v in H for w in tails(v)}
    print('Heads',len(H),'remaining pairs',len(P))
    print('Pair counts by head length',sorted(Counter(len(v) for v,w in P).items()))
    print('Maximum lengths',max(len(v) for v,w in P),max(len(w) for v,w in P))
    stats=Counter()
    for v,w in sorted(P):
        verify(v,w,stats)
    print('CHECKED',dict(stats))


if __name__=='__main__':
    main()
