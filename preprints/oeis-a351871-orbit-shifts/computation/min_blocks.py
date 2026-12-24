"""Exact minimum heights of the gcd prefix (1,3,2)^n.
Uses only integer arithmetic. The lattice basis is reduced for speed,
and the entire final square is exhausted before output.
"""
from math import gcd, isqrt
import sys


def fwd(u, v):
    return -5*u+4*v, 4*u-2*v


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def red(a, b):
    while True:
        if dot(a,a) > dot(b,b):
            a,b = b,a
        den = dot(a,a)
        q = (2*dot(a,b)+den)//(2*den)
        if q == 0:
            break
        b = (b[0]-q*a[0], b[1]-q*a[1])
    if det(a,b)<0:
        b = (-b[0],-b[1])
    return a,b


def bounds(a, b, t, M):
    # 1<=x,y<=M is the box 11<=U<=M+10, 16<=V<=M+15.
    # Apply the inverse basis matrix at all four corners.
    c = [(u,v) for u in (11,M+10) for v in (16,M+15)]
    P = (a,b)
    for i in range(2):
        h = [det(z,P[1]) if i==0 else det(P[0],z) for z in c]
        yield range((min(h)+t-1)//t, max(h)//t+1)


def check(x, y, n):
    for _ in range(n):
        if gcd(x,y)!=1:
            return
        z = x+y+1
        if gcd(y,z)!=3:
            return
        x = 3+(y+z)//3
        if gcd(z,x)!=2:
            return
        y = 2+(z+x)//2
    return x,y


def minimum(a, b, n, t):
    M = max(1,isqrt(t)//3-15)
    tested = 0
    while True:
        best = None
        r1,r2 = bounds(a,b,t,M)
        for j in r1:
            for k in r2:
                x = a[0]*j+b[0]*k-10
                y = a[1]*j+b[1]*k-15
                if min(x,y)<1 or max(x,y)>M:
                    continue
                if best and (max(x,y),x,y)>=best[:3]:
                    continue
                tested += 1
                xy = check(x,y,n)
                if xy:
                    best = max(x,y),x,y,xy
        if best:
            size,x,y,last = best
            u,v = x+10,y+15
            q = 4*u*u+3*u*v-4*v*v
            assert q%t==0 and q!=0
            # Independent replay of actual terms and growth check.
            u,v = x,y
            for _ in range(n):
                for g in 1,3,2:
                    assert gcd(u,v)==g
                    u,v = v,g+(u+v)//g
            assert (u,v)==last
            assert 5**n*(2*x+3*y) <= 4**n*(2*u+3*v)
            return n,size,x,y,u,v,q//((-1)**n*t),tested
        M *= 2


def main(indices):
    if not indices or min(indices)<1: raise ValueError
    print('n,height,x,y,x_3n,y_3n,Q_end,checks')
    a,b,t = (1,0),(0,1),1
    for n in range(1,max(indices)+1):
        t *= 6
        a,b = red(fwd(*a),fwd(*b))
        assert det(a,b)==t
        if n in indices:
            print(*minimum(a,b,n,t),sep=',',flush=True)


if __name__=='__main__':
    main({i for r in sys.argv[1:] for i in
          (range(int(r.split('-')[0]), int(r.split('-')[1])+1)
           if '-' in r else [int(r)])})
