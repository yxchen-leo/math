"""A351871. Exact bound for finite-time growth on the mixed branch.
All certificate generation, all comparisons and both root brackets
use rational arithmetic only. Run python -B sharp_growth.py.
"""
from fractions import Fraction as F
from math import gcd
from collections import Counter
from word_check import test,affine

word=(3,1,2)+(1,1,2)*5
period=18
cycle0=[(0,9),(9,10),(10,8),(8,5),(5,2),(2,8),(8,1),(1,10),(10,0),(0,1),(1,2),(2,4),(4,5),(5,10),(10,4),(4,9),(9,2),(2,0)]
cycle1=[(6,9),(9,4),(4,2),(2,5),(5,8),(8,2),(2,1),(1,4),(4,6),(6,1),(1,8),(8,10),(10,5),(5,4),(4,10),(10,9),(9,8),(8,6)]


def graph():
    E={}
    for g in range(1,13):
        for a in range(1,13):
            for b in range(1,13):
                if gcd(a,b,12)!=1: continue
                x,y,z = g*a%12,g*b%12,(g+a+b)%12
                if x%2 and y%2: continue
                assert not (y%2 and z%2)
                edge = ((x,y),(y,z))
                E[edge] = min(E.get(edge,6),g,a+b)
    return E


def char(t): return t**36-35527*t**18+192
lo,hi = F(0),F(1)
for _ in range(140):
    m=(lo+hi)/2
    if char(m)>0:lo=m
    else:hi=m
assert char(lo)>0>char(hi)
# z denotes the smaller positive root of t^36 - 35527*t^18 + 192.
# Coefficient i of a tuple is the multiplier of z^i.
def const(n):return (F(n),)+(F(0),)*35


def shift(A):
    # Multiply by z and reduce its 36th power.
    r = list((F(0),)+A[:-1])
    r[0] -= 192*A[-1]
    r[18] += 35527*A[-1]
    return tuple(r)


def lin(A,x,B,y):
    return tuple(a*x+b*y for a,b in zip(A,B))


def times(A,x):return tuple(a*x for a in A)


def interval(A):
    if not any(A): return F(0),F(0)
    a=b=F(0)
    for i,c in enumerate(A):
        p,q = rootpowers[i]
        if c>0:a+=p*c;b+=q*c
        elif c<0:a+=q*c;b+=p*c
    return a,b


rootpowers = [(lo**i,hi**i) for i in range(36)]


def cmp(A,B):
    if A==B:return 0
    l,u = interval(lin(A,1,B,-1))
    assert u<0 or l>0, ('refine root bracket',l,u)
    return 1 if l>0 else -1


def pull(weight,d):
    a,b = weight
    v = times(shift(b),F(1,d))
    return v,lin(v,1,shift(a),1)


def certificate(E):
    zero=const(0)
    weights={v:(zero,zero) for v,u in E}
    h=const(1)
    for _ in range(18):h=shift(h)
    base=(times(const(8370),F(1,25599)),lin(const(1),1,h,-F(1,25599)))
    # base is a left eigenvector of the inverse lap matrix at z^18.
    for cyc,scale in ((cycle0,F(1)), (cycle1,F(105765,100000))):
        start=tuple(times(A,scale) for A in base)
        w=start
        for i in range(period-1,-1,-1):
            assert E[cyc[i],cyc[(i+1)%period]]==word[i]
            w=pull(w,word[i])
            weights[cyc[i]]=w
        assert w==start
    for k in range(40):
        new=weights.copy()
        for (v,u),d in E.items():
            w=pull(weights[u],d)
            new[v]=tuple(a if cmp(a,b)>=0 else b for a,b in zip(new[v],w))
        if new==weights:
            return weights,k
        weights=new
    raise ValueError('certificate failed to stabilize')


def verify(E,W):
    assert len(W)==108
    margins=Counter()
    for a,b in W.values():
        for A in a,b:
            l,h=interval(A)
            assert F(1,10)<l<=h<2
    for (v,u),d in E.items():
        w=pull(W[u],d)
        check=tuple(cmp(a,b) for a,b in zip(W[v],w))
        assert min(check)>=0
        margins[check]+=1
    print('exact coefficient comparisons',dict(margins))


def equality_edges(E,W):
    # Equality edges in both coefficients. Passing to a higher
    # effective divisor makes both inequalities strict.
    live={v:{u:u for (z,u),d in E.items() if z==v and W[z]==pull(W[u],d)}
          for v in W}
    assert all(E[v,u]<6 for v in live for u in live[v])
    from low_alphabet import components
    recurrent=components(live)
    assert len(recurrent)==2
    for cyc in (cycle0,cycle1):
        assert set(cyc) in recurrent
        for i,v in enumerate(cyc):
            u=cyc[(i+1)%18]
            assert set(live[v].values())&set(cyc)=={u}
            d=E[v,u]
            assert d==word[i]
            # q=d and g>d would imply a+b=d and the original
            # residue triple. No such triple occurs on the cycles.
            for a in range(1,d):
                b=d-a
                for g in range(12):
                    assert (g*a%12,g*b%12,(g+d)%12)!=(v[0],v[1],u[1])
    print('equality graph',sum(map(len,live.values())),
          'edges; recurrent sizes',list(map(len,recurrent)))


def rational_certificate(W):
    A=133646852630583746359
    B=10**20
    H=10**30
    def cut(A):
        l,h=interval(A)
        assert int(l*H)==int(h*H)
        return int(l*H)
    P={v:tuple(cut(a) for a in t) for v,t in W.items()}
    for (v,u),d in graph().items():
        x,y=P[v]
        a,b=P[u]
        assert A*d*x>=B*b and A*d*y>=B*(d*a+b)
    # Compare the entire certificate with the Lean source.
    from pathlib import Path
    import re
    lean=Path(__file__).with_name("A351871Speed.lean").read_text(encoding="utf-8-sig")
    items=[tuple(map(int,x)) for x in re.findall(r'\((\d{20,}),(\d{20,})\)',lean)]
    assert items==[P.get((i,j),(H,H)) for i in range(12) for j in range(12)]
    print('rounded certificate matches Lean source')


def main():
    E=graph()
    W,rounds=certificate(E)
    verify(E,W)
    equality_edges(E,W)
    rational_certificate(W)
    print('states',len(W),'edges',len(E),'rounds',rounds)
    print('growth rate between',int(10**20/hi),'and',int(10**20/lo)+1,'in units of 10^-20')
    print('backward map',affine(word))
    assert affine(word)==(25599,-30364,46416,-8370,9928,-15183)
    yes,cert=test(word)
    print('local circuits',cert)
    assert yes


if __name__=='__main__':
    main()
