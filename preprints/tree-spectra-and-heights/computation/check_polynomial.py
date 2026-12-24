"""Exact characteristic-zero checks of common polynomial factors.

Interpolate in t=X/Y from d*n+1 integer values. Each homogeneous gcd keeps
its order at infinity Y=0 separately. Arrays store coefficients low to high.
The joint projectors come from check_shapes.py and keep their integer n!
multipliers; they are unchanged by units of Q[X,Y].
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
from check_shapes import flatten, submatrix, det, joint, matching

ONE=(F(1),)


def normal(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def mul(a,b):
    if not a or not b:
        return ()
    r=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,x in enumerate(b):
            r[i+j]+=c*x
    return normal(r)


def add(a,b):
    r=list(a)+[0]*max(0,len(b)-len(a))
    for i,c in enumerate(b):
        r[i]+=c
    return normal(r)


def divmod_poly(a,b):
    assert b
    a=list(a)
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b)
        v=F(a[-1],b[-1])
        q[i]=v
        for j,x in enumerate(b):
            a[i+j]-=v*x
        a=list(normal(a))
    return normal(q),tuple(a)


def gcd(a,b):
    while b:
        _,r=divmod_poly(a,b)
        a,b=b,r
    return tuple(F(x,a[-1]) for x in a)


def interpolate(values):
    p=()
    binom=ONE
    diffs=list(values)
    for j in range(len(values)):
        p=add(p,mul(binom,(diffs[0],)))
        diffs=[b-a for a,b in zip(diffs,diffs[1:])]
        binom=mul(binom,(-F(j,j+1),F(1,j+1)))
    return p


class Form:
    # A gcd up to nonzero scalar, with a separate infinity order.
    def __init__(self,p=ONE,y=0):
        self.p=normal(p)
        self.y=y
        assert self.p and y>=0
    def degree(self):
        return len(self.p)-1+self.y
    def __eq__(self,u):
        return (self.p,self.y)==(u.p,u.y)
    def __mul__(self,u):
        return Form(mul(self.p,u.p),self.y+u.y)
    def __pow__(self,m):
        return prod((self for _ in range(m)),start=Form())
    def lcm(self,u):
        a,b=divmod_poly(u.p,gcd(self.p,u.p))
        assert not b
        return Form(mul(self.p,a),max(self.y,u.y))
    def divides(self,u):
        return self.y<=u.y and not divmod_poly(u.p,self.p)[1]


def common_form(coordinates,d):
    g=()
    y=d+1
    for vals in coordinates:
        if not any(vals):
            continue
        p=interpolate(vals)
        assert p and len(p)<=d+1
        g=gcd(g,p)
        y=min(y,d+1-len(p))
        if g==ONE and y==0:
            break
    return Form(g,y) if g else None


def minors(fun,d,mask):
    a=flatten(fun(0),mask)
    gs=[Form()]
    headers=[]
    for k in range(1,len(a)+1):
        mats=[flatten(fun(t),mask) for t in range(k*d+1)]
        rows=list(combinations(range(len(a)),k))
        cols=list(combinations(range(len(a[0])),k))
        entries={(i,j):[det(submatrix(m,i,j)) for m in mats]
                 for i,j in product(rows,cols)}
        g=common_form(entries.values(),k*d)
        if g is None:
            break
        gs.append(g)
        headers.append((rows,cols,entries))
    return gs,headers[-1]


def plucker(data,d,k):
    # The selected side was used as rows; choose any full-rank column basis.
    rows,cols,entries=data
    for j in cols:
        g=common_form((entries[i,j] for i in rows),k*d)
        if g:
            return k*d-g.degree()
    raise AssertionError("missing Plucker coordinate")


def prescribed(gs,lam):
    r=len(gs)-1
    x=lam+(0,)*(r-len(lam)+1)
    return prod((gs[j]**(x[j-1]-x[j]) for j in range(1,r+1)),start=Form())


def projections(fun,d,n,masks,ranks):
    N=n*d
    samples=[]
    for t in range(N+1):
        a=fun(t)
        samples.append(dict(joint(a,masks,n,ranks,True)) if any(a) else {})
    labels=set.union(*(set(v) for v in samples))
    for lam in sorted(labels):
        vectors=[v.get(lam,{}) for v in samples]
        keys=set.union(*(set(v) for v in vectors))
        g=common_form(([v.get(w,0) for v in vectors] for w in sorted(keys)),N)
        assert g is not None
        yield lam,g


def check(name,fun,d,masks,leaves,ns,expected=None):
    gs=[]
    h=[]
    for mask,leaf in zip(masks,leaves):
        g,data=minors(fun,d,mask)
        gs.append(g)
        h.append(plucker(data,d,len(g)-1) if leaf else 0)
    ranks=[len(row)-1 for row in gs]
    if expected is not None:
        assert ([r[-1].degree() for r in gs],h)==expected
    stats=Counter()
    for n in ns:
        for mask,g,r in zip(masks,gs,ranks):
            for (lam,),a in projections(fun,d,n,(mask,),(r,)):
                assert a==prescribed(g,lam)
                stats["single"]+=1
        for lam,a in projections(fun,d,n,masks,ranks):
            G=Form()
            for g,u in zip(gs,lam):
                G=G.lcm(prescribed(g,u))
            assert G.divides(a)
            extra=sum(u[-1]*b for u,b,r in zip(lam,h,ranks) if len(u)==r)
            assert G.degree()+extra<=n*d
            stats["joint"]+=1
            stats["lcm_strict"]+=G.degree()<a.degree()
            stats["height_positive"]+=extra>0
            stats["sharp_with_height"]+=extra>0 and G.degree()+extra==n*d
    if expected is not None:
        print(name,"gcd degrees and support heights",expected,"checks",dict(stats))
    return stats


def run():
    total=Counter()
    star=(1,2,4)
    singles=(True,True,True)
    total+=check("diagonal",lambda t:(t*t,0,0,0,0,0,0,1),2,
                 star,singles,(2,3,4),([4,4,4],[0,0,0]))
    total+=check("W pencil",lambda t:(0,t,1,0,t-1,0,0,0),1,
                 star,singles,(2,3,4),([1,1,1],[0,0,0]))
    def moving(t):
        a=[0]*16
        a[0],a[1],a[14]=t*t,t,1
        return a
    b=check("moving 3x2x2",moving,2,(3,4,8),singles,(2,3,4),([3,3,3],[1,0,0]))
    assert b["sharp_with_height"]>0
    total+=b
    rng=Random(14916)
    for i in range(15):
        f=[(rng.randrange(-2,3),rng.randrange(-2,3)) for _ in range(8)]
        total+=check("random",lambda t:tuple(a*t+b for a,b in f),1,star,singles,(2,3,4))
    base=lambda i:matching(i,((0,1),(2,3)))
    alt=lambda i:matching(i,((0,2),(1,3)))
    pencil=lambda t:tuple(t*base(i)+alt(i) for i in range(16))
    total+=check("binary tree",pencil,1,(1,2,4,8,3),(1,1,1,1,0),(2,3,4))
    p,q=(minors(pencil,1,i)[0][-1] for i in (3,5))
    assert p.lcm(q).degree()==8
    signed=((1,1,1,1),)*2
    for m in ((3,5),(5,3)):
        out=dict(projections(pencil,1,4,m,(4,4)))[signed]
        assert out.degree()==4 and not p.lcm(q).divides(out)
    print("crossing pencil: both orders nonzero; proposed degree 8 exceeds 4")
    print("PASS: homogeneous divisibility checks",dict(total))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks use assertions")
    run()
