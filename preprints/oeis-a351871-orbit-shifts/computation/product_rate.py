"""Construct the integer coefficient certificate in A351871Product.lean.
No floating-point tests. Use `python -B product_rate.py`.
"""
from math import gcd

K=100000

def lower(g):
    val=g**993*K**1000
    a,b=0,K*g+1
    while b>a+1:
        m=(a+b)//2
        if m**1000<=val:a=m
        else:b=m
    return a

def cells():
    for g in range(1,13):
        for a in range(1,13):
            for b in range(1,13):
                if gcd(a,b,12)!=1:continue
                x,y,z=g*a%12,g*b%12,(g+a+b)%12
                if x%2 and y%2:continue
                yield g,(x,y),(y,z)

def score(v):
    x,y=v
    return (100+20*(2 if y%2 else x%2))*K

def make():
    E={}
    for g,v,u in cells():
        if (v,u) not in E:E[v,u]=g
    W={v:(K,K) for v,u in E}
    L={i:lower(i) for i in range(1,14)}
    for i in range(10000):
        old=W.copy()
        for (v,u),g in E.items():
            x,y=W[v];a,b=W[u]
            c=g*L[g]
            W[v]=max(x,(b*K+c-1)//c),max(y,((g*a+b)*K+c-1)//c)
        if W==old:break
    assert W==old
    print('round',i,'weights',len(W),[min(min(p) for p in W.values()),max(max(p) for p in W.values())],L)
    for g,v,u in cells():
        x,y=W[v];a,b=W[u]
        assert K<=x<=18*K and K<=y<=18*K
        assert K*b<=L[g]*g*x and K*(g*a+b)<=L[g]*g*y
        assert K*(b*g+score(u))<=L[g]*score(v)
        assert K*15*b<=L[13]*26*x and K*(26*a+15*b)<=L[13]*26*y,(g,v,u)
        assert K*score(u)<=L[13]*score(v)
    print('CHECKED')
    return W,L

if __name__=='__main__':make()
