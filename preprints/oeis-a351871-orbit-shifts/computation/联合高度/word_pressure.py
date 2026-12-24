"""Finite proof for mixed A351871 words. Python 3, standard library only.
Computes a strictly positive integer vector and checks all 10800 inequalities.
All operations, including the upper bounds on the infinite sums, are integral.
"""
from math import gcd

M=120
U,V=59,40
Q=10**12
K=24

def ceil_scaled(n):
    # Find and verify the least r such that r/Q >= n^(-U/V).
    h=n**U
    b=Q**V
    l,r=0,Q
    while r-l>1:
        a=(l+r)//2
        if a**V*h>=b:r=a
        else:l=a
    if not (r-1)**V*h<b<=r**V*h:
        raise ArithmeticError("root")
    return r

def caps():
    # Keep K+1 terms, bound later ones by the integral from K to infinity.
    out=[]
    for g in range(1,M+1):
        w=[ceil_scaled(g+j*M) for j in range(K+1)]
        n=g+K*M
        tail=(w[-1]*V*n + M*(U-V)-1)//(M*(U-V))
        out.append(sum(w)+tail)
    return out

def graph():
    states=[(x,y) for x in range(M) for y in range(M) if x*y%2==0]
    index={t:i for i,t in enumerate(states)}
    c=caps()
    G=[]
    for x,y in states:
        E=[]
        for g in range(1,M+1):
            d=gcd(g,M)
            if x%d or gcd(x//d,y-g,M//d)!=1:continue
            v=((g*(y-g)-x)%M,x)
            if v in index:E.append((index[v],c[g-1]))
        G.append(E)
    return G

def apply(G,x):
    return [sum(c*x[j] for j,c in row) for row in G]

def verify():
    G=graph()
    print('vertices',len(G),'edges',sum(map(len,G)),flush=True)
    x=[Q]*len(G)
    for i in range(110):
        x=[(a+Q-1)//Q for a in apply(G,x)]
    y=apply(G,x)
    diffs=[999*Q*v-1000*u for u,v in zip(y,x)]
    if len(x)!=10800 or min(x)<=0 or min(diffs)<0:
        raise ArithmeticError(('failed',min(x),min(diffs)))
    print('min',min(x),'max',max(x),'minimum slack',min(diffs))
    print('All rows satisfy M_s x <= (999/1000) x.')
if __name__=='__main__':
    verify()
