"""Independent exact tests of the displacement gaps and the two integer steps."""
from itertools import combinations
from math import factorial
from random import Random


def det(M):
    if not M:
        return 1
    return sum((-1)**i * x * det([r[:i]+r[i+1:] for r in M[1:]])
               for i,x in enumerate(M[0]))


def dot(a,b):
    return sum(i*j for i,j in zip(a,b))


def minors():
    rng=Random(252)
    checks=0
    for p in range(1,6):
        for E in (3,7,15,50):
            for _ in range(100):
                rows=[[1]+[1<<rng.randrange(E) for j in range(p-1)] for i in range(p+1)]
                co=[(-1)**j*det(rows[:j]+rows[j+1:]) for j in range(p+1)]
                B=factorial(p+1)<<(p*E)
                assert sum(map(abs,co))<=B
                assert all(dot(co,col)==0 for col in zip(*rows))
                if not any(co):
                    continue
                # Scaled synthetic rows satisfying both the modulus and the height hypotheses.
                C=100*p*(1<<E)
                b=1<<(B*C+1).bit_length()
                c=b*2
                u=[[rng.randrange(-99,100) for i in range(p)] for j in range(3)]
                R=[dot(row,u[0]) for row in rows]
                F=[dot(row,u[1]) for row in rows]
                P=[dot(row,u[2])*b*c-b*r-f for row,r,f in zip(rows,R,F)]
                X=[t+b*r+f for t,r,f in zip(P,R,F)]
                assert B*max(map(abs,R))<c and B*max(map(abs,F))<b
                assert all(t%(b*c)==0 for t in X) and dot(co,P)==0
                assert dot(co,R)==0 and dot(co,F)==0
                checks+=1
    print("nonzero cofactor tests",checks)


def orbit(n,x,N):
    y=x
    plus,minus=[(n,n+2-x)],[(n,x)]
    for m in range(n+1,n+N+1):
        D=m+1-2*y
        y=2*y-m*(D<=0)
        assert 1<=y<=m
        if D>0:
            assert m+2-y==1+D
            plus.append((m,m+2-y))
        else:
            assert y==1-D
            minus.append((m,y))
    return plus,minus


def check(z):
    for (m,u),(t,v) in zip(z,z[1:]):
        assert (u<<(t-m))==t+v
    for i in range(1,len(z)-1,5):
        s,V=z[i]
        j=min(i+9,len(z)-1)
        H=z[j][0]-s
        M=z[0][0]
        K=(s-z[i-1][0])
        dist=[t-s for t,w in z[i+1:j+1]]
        E=max(1,H//3)
        ell=[(d+E-1)//E for d in dist]
        powers=[1<<(l*E-d) for d,l in zip(dist,ell)]
        common=M*((1<<H)+sum((q<<H)//(1<<(l*E)) for q,l in zip(powers,ell)))
        residual=((s-M)<<E)+sum((s-M+d)<<(E-d) for d in dist if d<=E)
        error=z[j][1]+sum((s-M+d)<<(H-d) for d in dist if d>E)
        X=(s+V)<<H
        assert X==common+(residual<<(H-E))+error
        assert X%(1<<(H+K))==0
        assert 0<=residual<=(2*(s-M)+2)*(1<<E)
    return len(z)-1


def charging(z):
    H=20
    for d in [1,3,5,10]:
        marked={}
        for i in range(1,len(z)-d-1):
            s=z[i][0]
            h=s-z[i-1][0]
            if h<3 or z[i+d+1][0]>s+H:
                continue
            for j in range(i+1,i+d+2):
                marked[j]=marked.get(j,0)+h
        assert max(marked.values(),default=0)<=H+max(
            (t-m for (m,u),(t,v) in zip(z,z[1:])), default=0)


def packing():
    # Tiny integer model, with exact cancellation allowed.
    for p in range(1,5):
        for co in combinations([-64,-18,-2,-1,0,1,2,9,18,64],p):
            S={0}
            for c in co:
                S={s+(c<<e) for s in S for e in range(9)}
            H=20
            F=1
            for i in range(1,p+1):
                F=(1+(8*i*H).bit_length())**i+i*(i-1)*(2*i).bit_length()*F
            assert len([v for v in S if abs(v)<=H])<=F


if __name__=="__main__":
    rng=Random(177356)
    count=steps=0
    for n in list(range(1,51))+[2**a-1 for a in [8,10,20,30,53,64,128,512,1024]]:
        seeds=range(1,n+1) if n<100 else [1,2,n,n//2]+[rng.randint(1,n) for j in range(20)]
        for x in seeds:
            N=max(150,5*n.bit_length())
            for z in orbit(n,x,N):
                steps+=check(z)
                charging(z)
            count+=1
    print("orbits, both signs together",count,steps)
    minors()
    packing()
    print("ok")
