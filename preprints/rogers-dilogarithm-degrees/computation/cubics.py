"""Cubic order and exponent computation for MO 512872. Standard library.
Input from Lu, Corollary 1.2: if there is more than one exceptional-unit
orbit, a totally real cubic order is maximal with the given discriminant.
"""
from itertools import product
COUNT={2:42,3:18,4:12,5:12}
UNIT=(1,0,0)

def discriminant(a,b,c):
    return a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c

def mul(x,y,t):
    # theta^3=t theta^2+(3-t)theta-1
    z=[0]*5
    for i,a in enumerate(x):
        for j,b in enumerate(y):z[i+j]+=a*b
    for i in (4,3):
        z[i-1]+=z[i]*t
        z[i-2]+=z[i]*(3-t)
        z[i-3]-=z[i]
    return tuple(z[:3])

def complement(x):
    return 1-x[0],-x[1],-x[2]

def det(R):
    (a,b),(c,d)=R
    return a*d-b*c

def change(Q,P):
    # Q P^{-1}, in the exponent lattice
    (a,b),(c,d)=P
    m=det(P)
    assert m
    raw=[(x*d-y*c,a*y-b*x) for x,y in Q]
    if all(i%m==j%m==0 for i,j in raw):
        return tuple((i//m,j//m) for i,j in raw)

def reflect(M):
    (a,b),(c,d)=M
    return ((d,c),(b,a))

def monomials(t,R=11):
    x,y=(0,1,0),(1,-1,0)
    u,v=(3-t,t,-1),(2,t-1,-1)
    assert mul(x,u,t)==mul(y,v,t)==UNIT
    U={0:UNIT}
    V={0:UNIT}
    for a in range(R):
        U[a+1]=mul(U[a],x,t)
        U[-a-1]=mul(U[-a],u,t)
        V[a+1]=mul(V[a],y,t)
        V[-a-1]=mul(V[-a],v,t)
    table={(a,b):mul(X,Y,t) for a,X in U.items() for b,Y in V.items()}
    inv={x:r for r,x in table.items()}
    assert len(inv)==(2*R+1)**2
    return table,inv

def vanishes(poly,w,t):
    a,b,c=poly
    w2=mul(w,w,t)
    w3=mul(w2,w,t)
    return all(w3[i]+a*w2[i]+b*w[i]+c*UNIT[i]==0 for i in range(3))

def verify():
    answer=[]
    for t in COUNT:
        D=(t*t-3*t+9)**2
        assert D==discriminant(-t,t-3,1)
        table,inv=monomials(t)
        R=sorted((r,inv[complement(x)]) for r,x in table.items() if complement(x) in inv)
        assert len(R)*3==COUNT[t]
        assert all(det(P)!=0 for P in R)
        # Every possible minimal polynomial has a root in this field.
        # A diagnostic finite bound is justified by the quartic estimate.
        possible={(a,e-1-c-a,c) for a,c,e in product(range(-99,100),(-1,1),(-1,1))
                  if discriminant(a,e-1-c-a,c)==D}
        full=set()
        for (a,b),(c,d) in R:
            x,y=table[a,b],table[c,d]
            u,v=table[-a,-b],table[-c,-d]
            full.update([x,y,u,v,complement(u),complement(v)])
        assert len(full)==COUNT[t]
        assert all(any(vanishes(P,w,t) for w in full) for P in possible)
        print('t',t,'D',D,'possible polynomials',len(possible),'exceptional units',len(full))
        for X,Z in product(R,repeat=2):
            M=change(Z,X)
            if M and -det(M)>2 and M<=reflect(M):
                assert X in (((1,0),(0,1)),((0,1),(1,0)))
                answer.append((t,-det(M),X[0],M))
    assert len(answer)==7
    assert sorted(m for t,m,x,A in answer)==[3,7,13,13,19,31,97]
    for r in sorted(answer):print(*r)
    return sorted(answer)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    verify()
