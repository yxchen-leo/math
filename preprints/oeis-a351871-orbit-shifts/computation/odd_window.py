"""Integer replay for the sharp 15/17 threshold in odd orbits.
Use Python 3.10+ without -O. 'mins N' also enumerates exact minimum
odd initial heights through length 8*N.
"""
from math import gcd, isqrt
from sys import argv

from min_blocks import red, det
from word_check import affine, data, allowed


def mass(x, y):
    return 5*x+13*y


def vertices(v,g):
    a,b,c,d,q=v
    return (g*b,a+b+g*g*q,g*d,c+d+g*g*q,g*q)


def falls(v):
    a,b,c,d,q=v
    return 100*max(mass(a,b), mass(c,d))<=99*2470*q


def compat(m,w):
    x=y=0
    for g in w[::-1]:
        x,y=(g*y-g*g-x)%m,x
        if gcd(x,y,m)!=gcd(g,m):
            return False
    return True


def short_tree():
    nodes=accepted=levels=steps=leaves=0
    def go(w,v,k):
        nonlocal nodes,accepted,levels,steps,leaves
        if falls(v):
            leaves+=1
            return
        nodes+=1
        levels=max(levels,k)
        steps=max(steps,len(w))
        assert k<29
        for g in (3,5,7,9,11,13,15):
            if compat(g,w):
                accepted+=1
                u=vertices(v,g)
                go(w+(g,),u,k+1)
                go(w+(g,1),vertices(u,1),k+1)
    go((),(494,0,0,190,1),0)
    assert 2*99**69<100**69
    print("nodes, legal extensions before testing the heights, leaves, max nonunits, max prefix")
    print(nodes,accepted,leaves,levels,steps)


def small():
    n=mx=0
    for x in range(1,500,2):
        for y in range(1,194,2):
            if max(5*x+7*y,3*x+13*y)>=2500 or gcd(x,y)==1:
                continue
            n+=1
            a,b=x,y
            for j in range(14):
                g=gcd(a,b)
                c=g+(a+b)//g
                if g==gcd(b,c)==1:
                    mx=max(mx,j)
                    break
                a,b=b,c
            else:
                raise ValueError((x,y))
    print("small nonunit starts, latest double",n,mx)


W=(11,1,5,1,11,1,17,1)
A,B,C,D,E,F=affine(W)
G=A*E-B*D


def local():
    expanding,center,primes=data(W)
    assert G==10285 and expanding
    print("reverse matrix and translation", A,B,C,D,E,F)
    print("determinant, center, exceptional primes",G,center,primes)
    cert={2:(2,1,1,1),5:(25,0,24,1),11:(121,11,88,10),
          17:(289,60,112,2),5897:(5897,0,2940,5897)}
    assert set(primes)|{2}==set(cert)
    for p,(m,x,y,k) in cert.items():
        assert m==(p*p if G%p==0 else p)
        u,v=x,y
        for i in range(k):
            u,v=allowed(W,m,u,v)
            if i+1<k:
                assert (u,v)!=(x,y)
        assert (u,v)==(x,y)
        print("verified p, modulus, X, Y, period",p,m,x,y,k)


def lin(t):
    x,y=t
    return A*x+B*y, D*x+E*y


def cover(a,b,z,T,M):
    corners=[(x-z[0],y-z[1]) for x in (1,M) for y in (1,M)]
    r=[det(p,b) for p in corners]
    s=[det(a,p) for p in corners]
    for i in range(-(-min(r)//T),max(r)//T+1):
        for j in range(-(-min(s)//T),max(s)//T+1):
            x,y=z[0]+i*a[0]+j*b[0],z[1]+i*a[1]+j*b[1]
            if 1<=x<=M and 1<=y<=M:
                yield x,y


def exact(x,y,n):
    assert x%2==y%2==1
    for _ in range(n):
        for g in W:
            if gcd(x,y)!=g:
                return None
            x,y=y,(x+y)//g+g
    return x,y


def impose(a,b,z,T,n):
    # Divisibility of each sum alone is weaker than divisibility of both
    # inputs. Restrict the index lattice to the required residue classes.
    for p in (5,11,17):
        for rep in range(3):
            u,v,w=a,b,z
            for g in W*n:
                if g==p and (u[0]%p or v[0]%p or w[0]%p):
                    if u[0]%p==0:
                        u,v=v,u
                        a,b=b,a
                    inv=pow(u[0],-1,p)
                    c,d=(-v[0]*inv)%p,(-w[0]*inv)%p
                    z=z[0]+d*a[0],z[1]+d*a[1]
                    b=b[0]+c*a[0],b[1]+c*a[1]
                    a,b=red((p*a[0],p*a[1]),b)
                    T*=p
                    assert det(a,b)==T
                    break
                assert (u[0]+u[1])%g==(v[0]+v[1])%g==(w[0]+w[1])%g==0
                u=u[1],sum(u)//g
                v=v[1],sum(v)//g
                w=w[1],sum(w)//g+g
            else:
                break
        else:
            raise AssertionError("rank greater than two")
    return a,b,z,T


def min_at(a,b,z,T,n):
    a,b,z,T=impose(a,b,z,T,n)
    i,j=det(z,b)//T,det(a,z)//T
    z=z[0]-i*a[0]-j*b[0],z[1]-i*a[1]-j*b[1]
    M=isqrt(T)//2
    best=None
    trials=0
    while not best:
        for x,y in cover(a,b,z,T,M):
            if best and max(x,y)>best[0]:
                continue
            trials+=1
            u=exact(x,y,n)
            if u:
                s=(max(x,y),x,y,*u)
                best=s if not best else min(s,best)
        M*=2
    print(n,*best,trials,sep=',',flush=True)


def minima(nmax):
    print("n,height,start_x,start_y,end_x,end_y,trials")
    a,b,z,T=(2,0),(0,2),(1,1),4
    for n in range(1,nmax+1):
        a,b=red(lin(a),lin(b))
        T*=G
        assert det(a,b)==T
        x,y=lin(z)
        z=x+C,y+F
        i,j=det(z,b)//T,det(a,z)//T
        z=z[0]-i*a[0]-j*b[0],z[1]-i*a[1]-j*b[1]
        min_at(a,b,z,T,n)


if __name__=='__main__':
    if not __debug__:
        raise ValueError("Run without -O")
    if len(argv)>1 and argv[1]=='mins':
        minima(int(argv[2]))
    else:
        short_tree()
        small()
        local()
