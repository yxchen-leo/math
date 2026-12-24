"""Independent finite n tests of the directional upper bound.

Use the sum of all transpositions on bit strings. On type (n-k,k)
its eigenvalue is C(n,2)-k*(n-k+1). Polynomial interpolation extracts
that type. No step computes the matrix for a four-copy rectangle with
the two alternating vectors used in the main solver.
"""
from functools import lru_cache
from itertools import product
from math import comb,prod,gcd
import random
import flag_scores as f
from check_flags import random_tree
from signed_tree import inside


@lru_cache(None)
def trans(n):
    moves=[(1<<i,1<<j) for i in range(n) for j in range(i)]
    return [tuple(x^(a|b) if bool(x&a)!=bool(x&b) else x for a,b in moves)
            for x in range(1<<n)]


def eig(n,k):
    return comb(n,2)-k*(n-k+1)


def omega(n,v):
    return [sum(v[y] for y in row) for row in trans(n)]


def part(n,k,v):
    den=1
    z=v
    for i in range(1+n//2):
        if i!=k:
            den*=eig(n,k)-eig(n,i)
            z=[a-eig(n,i)*b for a,b in zip(omega(n,z),z)]
    return z,den


def normalize(v):
    d=gcd(*v)
    return [a//d for a in v] if d else v


def act(n,G,v):
    z=list(v)
    for i in range(n):
        b=1<<i
        for x in range(1<<n):
            if not x&b:
                u,w=z[x],z[x+b]
                z[x]=G[0][0]*u+G[0][1]*w
                z[x+b]=G[1][0]*u+G[1][1]*w
    return z


def merge(n,W,u,v):
    if not W:
        return [a*b for a,b in zip(u,v)]
    z=[0]*(1<<n)
    for x,a in enumerate(u):
        if not a:
            continue
        mask=((1<<n)-1)^x
        y=mask
        while True:
            z[mask^y]+=a*v[y]
            if y==0:
                break
            y=(y-1)&mask
    return z


def audit(n,P,cost2,k,v,stats):
    assert any(v)
    assert cost2<=n*P.score
    assert all(k<=x.bit_count()<=n-k for x,a in enumerate(v) if a)
    stats["nonzero"]+=1
    stats["saturated"]+=int(cost2==n*P.score)
    for X in set(P.exceptions)|{(0,1),(1,0),(1,1),(1,-1),(3,-5)}:
        hi=P.rad(X)
        if hi<0:
            continue
        u,w=X
        z=act(n,((u,w),(-w,u)),v)
        j=max(x.bit_count() for x,a in enumerate(z) if a)
        for t in {P.delta,hi}:
            assert cost2<=n*P.active+t*(n-2*j),(n,P,cost2,k,X,t,j)
            stats["directions"]+=1


def sample(n,g,W,pairs,rng,stats):
    profiles={}
    root=min(g)
    bound=f.solve(g,W,pairs,observe=lambda v,p,d:profiles.__setitem__((v,p),d))
    def visit(v,p):
        if v<0:
            v0=[rng.randint(-5,5) for _ in range(1<<n)]
            score=0
        else:
            (u,s),(w,t)=[visit(i,v) for i in g[v] if i!=p]
            v0=merge(n,v in W,u,w)
            score=s+t
        if not any(v0):
            stats["zero"]+=1
            return v0,0
        if min(p,v)>=0:
            M=pairs[min(p,v),max(p,v)]
            v0=act(n,M if p<v else tuple(zip(*M)),v0)
        P=profiles[v,p]
        ch=[]
        for k in range(n//2+1):
            z,_=part(n,k,v0)
            if any(z):
                z=normalize(z)
                cost2=score+2*k*g[v][p]
                audit(n,P,cost2,k,z,stats)
                ch.append((z,cost2))
            else:
                stats["zero"]+=1
        assert ch
        return rng.choice(ch)
    h,=g[root]
    z,s=visit(h,root)
    if any(z):
        assert s<=n*bound.score
        stats["full"]+=1


def projector_tests(rng):
    total=0
    for n in range(1,11):
        for _ in range(3):
            v=[rng.randint(-5,5) for _ in range(1<<n)]
            den=prod(part(n,k,[0]*(1<<n))[1] for k in range(n//2+1))
            out=[0]*(1<<n)
            for k in range(n//2+1):
                w,d=part(n,k,v)
                assert omega(n,w)==[eig(n,k)*x for x in w]
                assert all(k<=x.bit_count()<=n-k for x,a in enumerate(w) if a)
                out=[u+a*(den//d) for u,a in zip(out,w)]
                total+=1
            assert out==[a*den for a in v]
    import rectangular_dp as r
    for v in r.unit4:
        z,d=part(4,2,v)
        assert [d*x for x in r.project(v)]==[6*x for x in z]
    print(f"PASS {total} projections through n=10, completeness, weights, eigenvalues, 16 columns at n=4")


def run():
    rng=random.Random(245670612)
    projector_tests(rng)
    ms=[(x,y) for x,y in product(product((-1,0,1),repeat=2),repeat=2) if x[0]*y[1]!=x[1]*y[0]]
    stats=dict(nonzero=0,zero=0,directions=0,saturated=0,full=0)
    count=0
    for n in range(1,11):
        times=45 if n<=6 else 18 if n<=8 else 6
        nf=stats["full"]
        for j in range(times):
            m=rng.randint(3,9)
            g=random_tree(m,rng)
            W={i for i in range(m-2) if rng.randrange(2)}
            pairs={e:rng.choice(ms) for e in inside(g)}
            sample(n,g,W,pairs,rng,stats)
            count+=1
        assert stats["full"]>nf
    print(f"PASS {count} sampled projections through n=10, exact integer directional inequalities",stats)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    run()
