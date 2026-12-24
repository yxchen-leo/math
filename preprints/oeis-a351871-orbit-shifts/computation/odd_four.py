"""Four isolated units or two consecutive units, for every odd orbit.
Checks the block contraction with exact rational convex polygons.
The proof and all pruning rules are in A351871-奇数轨道.md.
"""
from math import gcd
from fractions import Fraction as F
P=((10,12),(5,27))
B=20000
L=13


def makeH(points):
    order=sorted(set(points))
    if len(order)<=1:return order
    def cross(p,q,r):
        a,b=p;c,d=q;x,y=r
        return (c-a)*(y-b)-(d-b)*(x-a)
    H=[]
    for g in [order,order[::-1]]:
        l=[]
        for p in g:
            while len(l)>=2 and cross(l[-2],l[-1],p)<=0:l.pop()
            l.append(p)
        H+=l[:-1]
    return H


def restrict(P,a,b):
    if not P:return []
    H=[]
    for (x,y),(z,w) in zip(P,P[1:]+P[:1]):
        d,f=a*x+b*y,a*z+b*w
        if d==0:H.append((x,y))
        elif d*f<0:H.append(((d*z-f*x)/(d-f),(d*w-f*y)/(d-f)))
    return makeH(H)


def start(P):
    (a,b),(c,d)=P
    return [(F(0),F(0)),(F(1,a),F(0)),(F(d-b,a*d-b*c),F(a-c,a*d-b*c)),(F(0),F(1,d))]


def move(P,g,last,unit,L):
    t,r,s=g
    if r:P=restrict(P,s,-r)
    H=[]
    for x,y in P:
        a=(x+y)/t
        for z in ([F(0),a+t*unit] if t==L else [a,a+t*unit]):
            if last:H.append((y,z))
            else:
                H.append((z,y+z));H.append((z,y+z+unit))
    return makeH(H)


def alphabet(L):
 return [(t,0,0) for t in list(range(3,L,2))+[L]]+[(t,r,t-r) for t in range(4,L,2) for r in range(1,t,2) if gcd(t,r)==1]


def good(A,L):
 n=len(A)
 for i,(a,r,s) in enumerate(A):
    if r:
        if i and r>s:return False
        if i+1<n:
            b,v,w=A[i+1]
            e=a*s-1
            if not v and b!=L and e%b:return False
            if (v or b==L) and e<L:return False
            if a==4 and r==3 and i+2<n:return False
    if not r and a<L:
        if a in (3,5,7):
            for j in range(max(0,i-3),i):
                if A[j][0]==a:
                    if a!=5 or i-j!=3:return False
                    if A[j+1][0]<L and A[j+1][0]%2 and A[j+1][0]%5!=1:return False
        x=y=0
        for j in range(i-1,-1,-1):
            b,p,q=A[j]
            # Stop at the first box with both factors at least L.
            if not p and b!=L:
                if (y-x-1)%gcd(a,b):return False
                x,y=(b+1)*x-y+1-b*b,y-x-1
            elif p:
                if ((q+1)*x-y+1-q*b)%a:return False
                x,y=p*(x-b),q*(x-b)
            else:break
 return True


def check(n):
    bounds=[]
    def step(A,V):
        for g in alphabet(L):
            T=A+(g,)
            if not good(T,L):
                continue
            W=move(V,g,len(T)==n,F(1,B),L)
            if not W:
                continue
            if len(T)<n:
                step(T,W)
                continue
            m=max(a*x+b*y for a,b in P for x,y in W)
            assert isinstance(m,F) and m<=F(99,100), (T,m)
            bounds.append((m,T))
    step((),start(P))
    h,w=max(bounds)
    print(n,len(bounds),h,tuple(d if not r else (r,s) for d,r,s in w),flush=True)


def small():
    n=0
    latest=(-1,None)
    for x in range(1,B//10+1,2):
        for y in range(1,B//27+1,2):
            if max(a*x+b*y for a,b in P)>=B or gcd(x,y)==1:
                continue
            n+=1
            a,b=x,y
            for j in range(100):
                g=gcd(a,b)
                c=g+(a+b)//g
                if g==gcd(b,c)==1:
                    latest=max(latest,(j,(x,y)))
                    break
                a,b=b,c
            else:
                raise ValueError((x,y))
    print('small nonunit starts, latest double and witness',n,latest)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('Run without -O')
    for n in range(1,5):
        check(n)
    small()
