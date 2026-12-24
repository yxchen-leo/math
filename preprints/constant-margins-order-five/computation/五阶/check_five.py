"""Proof data for the order-five case of MathOverflow 198423.

Run with Python 3.10+ and assertions enabled. No packages or external files.
Rational intervals for logs, integer upper bounds for loss functions, and
exact rational summation. Sections 1 and 2 reuse the order-four log method.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import comb, lcm, prod
import json

if not __debug__:
    raise RuntimeError("run without -O")

S = 10**25
J = 30


def up(x, y):
    assert y > 0
    return -((-x)//y)


def small_log(a, b):
    assert 0 < b <= a <= 2*b
    z = Q(a-b, a+b)
    lo = sum(2*S*z**(2*j+1)/(2*j+1) for j in range(J))
    hi = lo + 2*S*z**(2*J+1)/((2*J+1)*(1-z*z))
    return lo.numerator//lo.denominator, up(hi.numerator, hi.denominator)


log2 = small_log(2, 1)


@cache
def ln(n):
    assert n > 0
    k = n.bit_length()-1
    lo, hi = small_log(n, 1 << k)
    return lo+k*log2[0], hi+k*log2[1]


@cache
def facts(n):
    assert n >= 0
    if not n:
        return 0, 0
    l, h = facts(n-1)
    a, b = ln(n)
    return l+a, h+b


@cache
def choose(n, m):
    assert 0 <= m <= n
    a,b = facts(n)
    c,d = facts(m)
    e,f = facts(n-m)
    return a-d-f, b-c-e


def parts(n, k=5, u=None):
    """All partitions with k entries including zeros, no entry above u."""
    if u is None:
        u=n
    if k == 1:
        if n <= u:
            yield (n,)
        return
    for i in range(min(n,u), (n+k-1)//k-1, -1):
        for t in parts(n-i,k-1,i):
            yield (i,)+t


def L(m):
    if not m:
        return 0, 0
    a,b=ln(m)
    c,d=facts(m)
    return m*S-m*b+c, m*S-m*a+d


def cut(m):
    assert 1 <= m <= 34
    if m<=6:
        return 16
    if m==7:
        return 32
    if m<=11:
        return 10
    return 4


def minus_log_central(m):
    return 2*m*log2[1]-choose(2*m,m)[0]


def small_m(m):
    """Poisson chords with 100 subdivisions per unit of the mean."""
    D=100*m
    lo,hi=L(m)
    end=D-(10 if m<=2 else 60)
    if m>=3:
        assert 2*hi<m*S
    worst={}
    for i in range(1,end+1):
        # H(x)=P(m(1-x))+L_m.  Evaluate an upper bound at x=i/D.
        b=D-i
        j,rem=divmod(b,100)
        H=hi-facts(j)[0]+up(b*(ln(b)[1]-ln(100)[0]-S)-rem*ln(j+1)[0],100)
        assert H>=0
        for v in [i-1,i]:
            # Freeze the decreasing prefactor at the left endpoint.
            # At the left endpoint of the very first cell H(0)=0 exactly.
            if not v:
                continue
            h=H if v==i else prior
            z=Q(D-i+1,D)
            if m<=2:
                checks={'one':(1+4*z*z)*h*D/v-lo}
            else:
                checks={'two':(2+3*z*z/(2-z))*h*D/v-2*lo+minus_log_central(m)}
                for d in range(1,5):
                    checks['heavy_'+str(d)]=(1+(4-d)*z*z)*h*D/v-lo+Q(9*d*S,25*m)
            for name,y in checks.items():
                error=Q(S,15 if name=='two' else 30)
                assert y+error<0,(m,i,v,name)
                worst[name]=max(y,worst.get(name,y))
        prior=H
    return dict(m=m,cells=end,gap_floor_millionths={
        k:int((-v)*10**6//S) for k,v in worst.items()})


def large_m(m):
    lo,hi=L(m)
    gap=None
    count=0
    for t in parts(m,u=m-1):
        a=sum((m*m+4*(m-i)**2)*(hi-L(m-i)[0])for i in t)
        h=m*m*lo-a
        assert 2*(cut(m)-1)*h > m*m*S, (m,t,h)
        if gap is None or h<gap:
            gap=h
            worst=t
        count+=1
    return dict(m=m,rows=count,largest=worst,gap_floor_millionths=gap*10**6//(m*m*S))


def edge_weights(n,m):
    c0,c1=choose(n,m)
    a,b=ln(m)
    c,d=ln(n-m)
    e,f=ln(n)
    p0=m*a+(n-m)*c-n*f
    p1=m*b+(n-m)*d-n*e
    g=c1+p1
    w=[]
    for t in range(n):
        i,r=divmod(t*m,n)
        loss=(n-r)*choose(n-t,m-i)[1]-n*c0-t*p0
        if r:
            loss+=r*choose(n-t,m-i-1)[1]
        w.append(max(0,up(loss,n)))
    return g,minus_log_central(m),w


def dynamic(w,n,k):
    a=[0]
    for _ in range(k):
        a=[max(a[i]+w[j-i] for i in range(max(0,j+1-len(w)),min(len(a),j+1)))
           for j in range(min(n+1,len(a)+len(w)-1))]
    return a


def vectors(n,w):
    v=[up((n-i)**2*u,n*n)for i,u in enumerate(w)]
    a=[u+up(12*(n-i)**2*u,n*(3*n+i))for i,u in enumerate(w)]
    b=[2*u+up(3*(n-i)**2*u,n*(n+i))for i,u in enumerate(w)]
    return v,a,b

def row_sets(n,g,h,w,v,a,b):
    """Candidate multisets of row shapes. All numbers bound costs from above."""
    rows=[]
    for t in parts(n,u=n-1):
        u0,v0,a0,b0=(sum(x[i]for i in t)for x in (w,v,a,b))
        tail=u0-max(w[i]for i in t)
        rows.append((a0+g,b0+2*g+h,u0,v0,up(3*tail,4),up(2*tail,3),t))
    rows.sort(reverse=True)
    # Bound every possible completion by the best remaining score.
    best2=[0]*len(rows)
    for i in reversed(range(len(rows))):
        best2[i]=rows[i][1] if i==len(rows)-1 else max(rows[i][1],best2[i+1])
    groups=[]
    def visit(prefix,beg,score1,score2):
        left=5-len(prefix)
        if left:
            for j in range(beg,len(rows)):
                r=rows[j]
                if score1+left*r[0]<0:
                    break
                if score2+r[1]+(left-1)*best2[j]<0:
                    continue
                visit(prefix+(r,),j,score1+r[0],score2+r[1])
            return
        assert score1>=0 and score2>=0
        for j,r,constant in [(3,1,g),(4,1,g),(5,2,2*g+h)]:
            cost=constant+sum(t[j]for t in prefix)+sum(sorted(t[2]-t[j]for t in prefix)[:r])
            if cost<0:
                return
        groups.append(tuple(sorted((t[-1]for t in prefix),reverse=True)))
    visit((),0,0,0)
    assert len(set(groups))==len(groups)
    return set(groups)


@cache
def options(t):
    return tuple(sorted(set(permutations(t))))


def matrices(n,groups):
    """One or more labelings of each surviving orbit. Never assume uniqueness."""
    for group in sorted(groups):
        t=sorted(group,key=lambda v:(len(options(v)),v))
        def visit(x,y,ties):
            i=len(x)
            if i==4:
                if tuple(sorted(y,reverse=True))!=t[4]:
                    return
                if t[3]==t[4] and y>x[3]:
                    return
                T=x+(y,)
                shape=tuple(sorted((tuple(sorted(z,reverse=True))for z in zip(*T)),reverse=True))
                if shape in groups:
                    yield T
                return
            for row in options(t[i]):
                if t[i-1]==t[i] and row>x[i-1]:
                    continue
                if any(row[j]<row[j+1]for j in ties):
                    continue
                new=tuple(map(int.__sub__,y,row))
                if min(new)<0:
                    continue
                rest=tuple(j for j in ties if row[j]==row[j+1])
                yield from visit(x+(row,),new,rest)
        yield from visit((t[0],),tuple(n-i for i in t[0]),tuple(j for j in range(4)if t[0][j]==t[0][j+1]))


def forest_succeeds(T,g,h,w):
    edges=sorted(((w[v],i,5+j)for i,row in enumerate(T)
                  for j,v in enumerate(row) if v and w[v]),reverse=True)
    for r in (1,2):
        for side in (range(5),range(5,10)):
            for omit in combinations(side,r):
                cost=r*g+(h if r==2 else 0)
                label=list(range(10))
                for q,i,j in edges:
                    a,b=label[i],label[j]
                    if i in omit or j in omit or a==b:
                        cost+=q
                    else:
                        label=[a if c==b else c for c in label]
                if cost<0:
                    return True
    return False


def representative(T):
    # Reduce by arbitrary row and column permutations for the direct sum.
    return min(tuple(sorted(tuple(row[j]for j in p)for row in T))for p in permutations(range(5)))


@cache
def choices(n,m,row):
    def entries(v,s):
        if len(v)==1:
            if 0<=s<=v[0]:
                yield (s,)
            return
        for x in range(max(0,s-sum(v[1:])),min(v[0],s)+1):
            for a in entries(v[1:],s-x):
                yield (x,)+a
    data=[]
    for t in entries(row,m):
        num=prod(comb(a,b)for a,b in zip(row,t))
        den=prod(comb(n-a,m-b)for a,b in zip(row,t))
        assert den>0
        data.append((t,num,den))
    d=lcm(*(r[2]for r in data))
    return d,[(t,x*(d//y))for t,x,y in data]


def exact(n,m,T):
    assert len(T)==5 and all(sum(v)==n for v in (*T,*zip(*T)))
    data=sorted([choices(n,m,row) for row in T],key=lambda r:len(r[1]))
    def product(rows):
        mass={(0,)*5:1}
        for d,terms in rows:
            nxt=Counter()
            for s,h in mass.items():
                for a,z in terms:
                    v=tuple(map(int.__add__,s,a))
                    if max(v)<=m:
                        nxt[v]+=h*z
            mass=nxt
        return mass
    a,b=product(data[:2]),product(data[2:])
    total=sum(v*b.get(tuple(m-i for i in s),0) for s,v in a.items())
    return Q(total*comb(n,m)**15, prod(d for d,t in data))


def prove_pair(n,m):
    g,h,w=edge_weights(n,m)
    v,a,b=vectors(n,w)
    if dynamic(a,n,5)[n]+g<0:
        return 'one'
    vt=dynamic(v,n,4)
    ut=dynamic([u+3*t for u,t in zip(w,v)],n,5)[n]
    possible=[i for i in range(n) if v[i]+vt[n-i]+ut+g>=0]
    if not possible or max(possible)*5<n:
        return 'entry'
    if dynamic(b[:max(possible)+1],n,5)[n]+2*g+h<0:
        return 'two'
    groups=row_sets(n,g,h,w,v,a,b)
    checked=0
    direct=[]
    for T in matrices(n,groups):
        checked+=1
        if not forest_succeeds(T,g,h,w):
            direct.append(T)
    reps=sorted({representative(T) for T in direct})
    results=[]
    for T in reps:
        z=exact(n,m,T)
        assert z>1,(n,m,T,z)
        results.append(dict(B=T,Z=str(z)))
    return dict(n=n,m=m,groups=len(groups),matrices=checked,outside_forest=len(direct),exact=results)


def main():
    first=[small_m(i) for i in range(1,7)]
    second=[large_m(i) for i in range(7,35)]
    cases=[]
    counts=Counter()
    for m in range(1,35):
        for n in range(2*m,cut(m)*m):
            item=prove_pair(n,m)
            if isinstance(item,str):
                counts[item]+=1
            else:
                cases.append(item)
                counts["row_sets"]+=1
    totals=dict(small_m_cells=sum(t["cells"]for t in first),
                large_m_rows=sum(t["rows"]for t in second),
                pairs=sum(counts.values()),stages=dict(counts),
                groups=sum(t["groups"]for t in cases),
                matrices=sum(t['matrices']for t in cases),
                outside_forest=sum(t['outside_forest']for t in cases),
                exact=sum(len(t['exact'])for t in cases))
    print(json.dumps(dict(totals=totals,scale=S,terms=J,small=first,large=second,cases=cases),indent=2))


if __name__=='__main__':
    main()
