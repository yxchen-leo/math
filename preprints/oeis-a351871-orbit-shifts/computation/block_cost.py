"""Exact certificates with a penalty for leaving the two extremal circuits.
Run with python -B block_cost.py. No floating point or nonstandard libraries.
"""
from functools import cmp_to_key, lru_cache
from fractions import Fraction as F
from math import gcd
from sharp_growth import (cycle0, cycle1, word, const, cmp, pull, times, interval,
                          lin, shift)
from product_rate import cells
from product_min import calculate, tight

CIRCUIT = {(v,c[(i+1)%18]):word[i]
           for c in (cycle0,cycle1) for i,v in enumerate(c)}
CORE = set(cycle0+cycle1)
SPECIAL = (4,16)  # exact x=y with x=4 mod 12
ENTRY = F(459,400)
FACTOR = F(4,3)
STEP = F(10001,10000)

def price(v,u,g,entry):
    if CIRCUIT.get((v,u)) == g:
        return F(1)
    return entry if u in CORE else STEP

def graph_lower():
    V,path,E,D=calculate()
    T=tight(V,E)
    assert set(T)==CORE and all(len(T[x])==1 for x in T)
    assert {(v,T[v][0][0]):T[v][0][1] for v in T}==CIRCUIT
    # The smallest actual label on each edge, plus the next larger
    # possible label on a critical edge, relaxed to d+1.
    trials=[(v,u,g) for (v,u),g in E.items()]
    trials += [(v,u,d+1) for (v,u),d in CIRCUIT.items()]
    coefs=[(v,u,192*(price(v,u,g,FACTOR)/g)**18) for v,u,g in trials]
    q={v:F(1) for v in V}
    for i in range(110):
        old=q.copy()
        for v,u,c in coefs:
            q[u]=max(q[u],q[v]*c)
        if old==q:break
    assert min(q.values())>=1
    for g,v,u in cells():
        assert g>=E[v,u]
        for b in g,g+12:
            assert 192*price(v,u,b,FACTOR)**18*q[v]<=b**18*q[u]
    assert all(q[u]>=c*q[v] for v,u,c in coefs)
    print('gcd product',len(q),'vertices',len(coefs),'tests','stabilized at',i)
    return q

def graph_upper():
    E={}
    for g in range(1,13):
        for a in range(1,13):
            for b in range(1,13):
                if gcd(a,b,12)!=1:continue
                x,y,z=g*a%12,g*b%12,(g+a+b)%12
                if x%2 and y%2:continue
                v,u=(x,y),(y,z)
                d=min(g,6)
                if a+b>2 or (x,y)!=(4,4):
                    d=min(d,a+b)
                E[v,u]=min(E.get((v,u),6),d)
    # Special arrivals have both g>=4 and q>=4.
    for (v,u),d in list(E.items()):
        if u==(4,4):
            E[v,SPECIAL]=max(d,4)
    E[SPECIAL,(4,6)]=2
    assert len(CIRCUIT)==36
    for (v,u),d in CIRCUIT.items():
        assert E[v,u]==d
        # q=d on an edge of the circuit is impossible.
        for a in range(1,d):
            for g in range(12):
                assert (g*a%12,g*(d-a)%12,(g+d)%12)!=(v[0],v[1],u[1])
    return ([(v,u,d) for (v,u),d in E.items()] +
            [(v,u,d+1) for (v,u),d in CIRCUIT.items()])

def product(p,q):
    a=[F(0)]*71
    for i,x in enumerate(p):
        if not x:continue
        for j,y in enumerate(q):
            if y:a[i+j]+=x*y
    for k in range(70,35,-1):
        a[k-18]+=35527*a[k]
        a[k-36]-=192*a[k]
    return tuple(a[:36])

@lru_cache(None)
def compare(a,b):
    return cmp(a,b)

def diff(a,b):
    return lin(a,1,b,-1)

def turn(l,m,r):
    """Sign of (l.x-m.x)(r.y-m.y) - (m.x-r.x)(m.y-l.y)."""
    return compare(product(diff(l[0],m[0]),diff(r[1],m[1])),
                   product(diff(m[0],r[0]),diff(m[1],l[1])))

def hull(P):
    H=[]
    def order(a,b):
        return compare(b[0],a[0]) or compare(b[1],a[1])
    for e in sorted(set(P),key=cmp_to_key(order)):
        if H and compare(e[1],H[-1][1])<=0:continue
        while len(H)>1 and turn(H[-2],H[-1],e)>=0:
            H.pop()
        H.append(e)
    return H

def dominated(y,H):
    """One vertex or a convex combination of two dominates y coordinatewise."""
    a,b=y
    if any(compare(x,a)>=0 and compare(z,b)>=0 for x,z in H):
        return True
    for l,r in zip(H,H[1:]):
        if compare(l[0],a)>0 and compare(a,r[0])>0 and turn(l,y,r)>=0:
            return True
    return False

@lru_cache(None)
def weighted(w,d,t):
    return tuple(times(z,t) for z in pull(w,d))

def graph_bound():
    E=graph_upper()
    W={v:[] for v,u,d in E}
    h=const(1)
    for _ in range(18):h=shift(h)
    first=times(const(8370),F(1,25599)),lin(const(1),1,h,-F(1,25599))
    for cyc,scale in ((cycle0,F(1)),(cycle1,F(607,500))):
        start=tuple(times(A,scale) for A in first)
        w=start
        for i in range(17,-1,-1):
            w=pull(w,word[i])
            W[cyc[i]]=[w]
        assert w==start
    for k in range(16):
        T={v:list(p) for v,p in W.items()}
        for v,u,d in E:
            T[v].extend(weighted(w,d,price(v,u,d,ENTRY)) for w in W[u])
        T={v:hull(P) for v,P in T.items()}
        if T==W:break
        W=T
    assert len(W)==109
    for H in W.values():
        assert H
        for a,b in H:
            for f in a,b:
                l,h=interval(f)
                assert F(1,20)<l<=h<3
    count=0
    for v,u,d in E:
        for w in W[u]:
            assert dominated(weighted(w,d,price(v,u,d,ENTRY)),W[v]),(v,u,d)
            count+=1
    # The additive constant is 200, since R>4/3.
    assert ENTRY*(6*3+200)<F(4,3)*200
    assert ENTRY**8>3 and FACTOR**4>3
    print('growth',len(W),'vertices',len(E),'edges',sum(map(len,W.values())),
          'vectors, max per vertex',max(map(len,W.values())),'checks',count,'round',k)
    return W

if __name__=='__main__':
    graph_lower()
    graph_bound()
    print('CHECKED')
