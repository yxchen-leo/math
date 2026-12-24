"""Verify the degree-six sum-of-squares data for the centre with up to five representations.

Run with unmodified Python >= 3.10 and integer assertions enabled.
The search software and all floating point matrix computations are unnecessary.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("Do not disable assertions.")

empty=((),())
R=5

def mul(k,l):
    return tuple(sorted(k[0]+l[0])),tuple(sorted(k[1]+l[1]))

def mono(e=(),y=()):
    return tuple(sorted(e)),tuple(sorted(y))

def check_key(k,N):
    assert len(k)==2 and all(type(i)==int and 0<=i<N for a in k for i in a)
    return mono(*k)

def logbound(n,B):
    x=Q(n-1,n+1)
    # Terms up to x^299 inclusive and an explicit bound on the remainder.
    y=2*sum(x**(2*j+1)/(2*j+1) for j in range(150))
    v=int(y*B)
    assert 0<=v<=y*B and (y+2*x**301/(301*(1-x*x)))*B < v+1
    return v

def permutations(r):
    # swaps of consecutive rows, with each column reoriented to first sign +1
    N=1<<(r-1)
    for i in range(r-1):
        tab=[]
        for h in range(N):
            x=2*h
            if ((x>>i)^(x>>(i+1)))&1:x^=3<<i
            if x&1:tab.append((((1<<r)-1-x)//2,-1))
            else:tab.append((x//2,1))
        yield tuple(tab)

def combine_orbits(r, polys):
    """Collect signed monomials having the same average over row orderings."""
    actions=list(permutations(r))
    todo=set().union(*(p.keys() for p in polys))
    out=[{} for p in polys]
    while todo:
        x=todo.pop()
        seen={x:1}
        stack=[x]
        zero=False
        while stack:
            k=stack.pop()
            for table in actions:
                coeff=seen[k]
                ev=tuple(sorted(table[i][0] for i in k[0]))
                v=[]
                for j in k[1]:
                    i,t=table[j];coeff*=t;v.append(i)
                w=ev,tuple(sorted(v))
                if w not in seen:
                    stack.append(w);seen[w]=coeff
                elif seen[w]!=coeff:zero=True
        todo.difference_update(seen)
        if zero:continue
        for p,target in zip(polys,out):
            val=sum(sign*p.get(w,0) for w,sign in seen.items())
            if val:target[x]=val
    return out

def restrict(k,s,r):
    # Expand sums of variables that have identical first s rows.
    poly={empty:1}
    for h,cols in enumerate(k):
        for v in cols:
            nxt=defaultdict(int)
            for i in range(v,1<<(r-1),1<<(s-1)):
                w=mono([i]) if h==0 else mono((),[i])
                for x,c in poly.items():
                    nxt[mul(x,w)]+=c
            poly=nxt
    return poly

def moment(poly,k,s,r,coef):
    """Subtract the limiting zero-mean polynomial and record corrections.

    poly[0] holds the residual. poly[1], poly[2] multiply m^-1 and m^-2.
    """
    e,y=k
    j=y.count(0)
    assert j>0 and 2*len(e)+len(y)<=6 and len(y)%2==0
    def term(i,key,c):
        for u,v in restrict(key,s,r).items():
            poly[i][u]+=c*v*coef*comb(r,s)
    term(0,k,-1)
    def m(i,h,c):term(i,mono((0,)*h+e,y[j:]),c)
    if j==2:m(0,1,1)
    if j==4:
        m(0,2,3);m(1,1,-2)
    if j==6:
        m(0,3,15);m(1,2,-30);m(2,1,16)

def square(r,tag,terms,vec):
    """The columns of vec give the squared polynomials. Work with integers."""
    N=1<<(r-1)
    assert vec and len(vec[0]) and all(len(v)==len(vec[0]) for v in vec)
    assert all(type(i)==int for v in vec for i in v)
    @lru_cache(None)
    def dot(i,j):
        return sum(x*y for x,y in zip(vec[i-1],vec[j-1]))
    parts=[]
    cap=Counter()
    for key,z in terms:
        k=check_key(key,N)
        assert 0<abs(z)<=len(vec) and type(z)==int
        parts.append((k,abs(z),1 if z>0 else -1))
        if tag and type(tag[0])==str:
            assert not k[0] and len(k[1])==1
            cap[k]+=1
    out=defaultdict(int)
    for i,(x,a,s) in enumerate(parts):
        out[mul(x,x)]+=dot(a,a)
        for j in range(i):
            y,b,u=parts[j]
            out[mul(x,y)]+=2*s*u*dot(a,b)
    if cap:assert max(cap.values())==1
    err=Counter()
    if cap:
        # Squared Euclidean norm contributed by each column type.
        for k,i,_ in parts:
            err[k[1][0]]=dot(i,i)
    dot.cache_clear()
    return out,err

def subtract(out,k,tag,a,r,data):
    N=1<<(r-1)
    assert a==int(a)
    if tag==['unit_y2']:
        assert r==1 and k==empty and a>=0
        out[((0,0),(0,0))]-=1000*a
        return
    if not tag or type(tag[0])==int:
        w=check_key((tag,[]),N)
        out[mul(w,k)]-=1000*a
        return
    name=tag[0]
    w=mul(k,check_key((tag[1:],[]),N))
    if name=='dist':
        assert r>=2
        for i in range(N):
            out[mul(w,mono([i]))]+=(1000*(i&1)-data['rate'])*a
    else:
        assert name=='cut4' and r==4
        for i in range(N):
            n=i.bit_count()
            c=data['cost'] if n==0 else (1 if n in (1,3) else 0)
            out[mul(w,mono([i]))]+=(data['cut']-1000*c)*a

def polyr(r,data):
    B=data['scale']
    den=1000*B*B
    N=1<<(r-1)
    poly=[defaultdict(int) for _ in range(3)]
    res=poly[0]
    # Multiply the target polynomial by r to clear its one rational denominator.
    # All other contributions are multiplied by r before they are subtracted.
    log=logbound(r,B)
    res[empty]-=r*r*(data['delta']+log)*1000*B
    for i in range(N):
        res[mono((),(i,)*6)]-=r*r*data['margin']*1000*B
        for j in range(N):
            res[mono((),(i,j))]+=(r-2*i.bit_count())*(r-2*j.bit_count())*den+r*r*log*1000*B

    # (a) exact equalities of mean zero, except for the explicit correction terms
    for s,key,val in data['common']:
        if s>r:continue
        assert 1<=s<=R and type(val)==int
        k=check_key(key,1<<(s-1))
        moment(poly,k,s,r,r*val*1000*B)
    # (b) the column frequencies sum to 1
    for s,key,val in data['layer']:
        if s!=r:continue
        k=check_key(key,N)
        assert type(val)==int
        res[k]+=r*val*1000*B
        for i in range(N):res[mul(k,mono([i]))]-=r*val*1000*B
    # (c) nonnegative multiples and matrix squares
    linear=Counter()
    diag={'dist':Counter(),'cut4':Counter()}
    for s,tag,val in data['linear']:
        if s!=r:continue
        assert val>=0 and type(val)==int
        if tag and type(tag[0])==str and tag[0] in ('dist','cut4'):
            linear[tag[0]]+=val
        subtract(res,empty,tag,r*B*val,r,data)
    for s,tag,terms,vec in data['square']:
        if s!=r:continue
        assert tag!=['unit_y2']
        P,cap=square(r,tag,terms,vec)
        if cap:diag[tag[0]].update(cap)
        for k,v in P.items():subtract(res,k,tag,r*v,r,data)

    assert all(2*len(k[0])+len(k[1])<=6 and len(k[1])%2==0 for k in res)

    # Pair codes at a fixed output occur at most floor(r/2) times.
    # The larger norm in cut4 is needed on at most theta*m locations.
    pair_bound=Q(0)
    if r>=2:
        pair_bound=Q(r//2,comb(r,2))*(Q(linear['dist'],B*400)
             +Q(max(diag['dist'].values(),default=0),B*B))
        assert pair_bound<=Q(6,1000)
    quad_bound=Q(0)
    if r==4:
        theta=Q(223,1000)
        for i in range(N):
            size=Q(274 if i.bit_count() in (1,3) else 51,1000)
            assert diag['cut4'][i]<=size**2*B**2
        quad_bound=Q(linear['cut4'],B*400)+((1-theta)*Q(51,1000)+theta*Q(274,1000))**2
        assert quad_bound<=Q(15,1000)
    return poly,(pair_bound,quad_bound)

def pair(r,aa,bb,M):
    B=aa['scale']
    assert bb['scale']==B
    xa,ca=polyr(r,aa)
    xb,cb=polyr(r,bb)
    a0,a1,a2,b0,b1,b2=combine_orbits(r,xa+xb)
    unit=r*1000*B**2
    N=1<<(r-1)
    E=Q(r*(N*N+1),B)
    da=Q(sum(map(abs,a0.values())),unit)+E
    db=Q(sum(abs(M*M*b0.get(k,0)+M*b1.get(k,0)+b2.get(k,0))
             for k in b0.keys()|b1.keys()|b2.keys()),unit*M*M)+E
    def c1(k):
        # E over all fibers of size r with the weight 2^-m.
        # After row averaging a common signed sum involving s rows has
        # second moment bounded by choose(5,s)/(5 choose(r,s)).
        if not k[1]:return Q(1,r)
        assert len(k[1])==2
        def bound(h):
            b=min(h.bit_count(),r-h.bit_count())
            a=r-b
            return (2**b)*sum(comb(b,j)*Q(comb(5,a+j),5*comb(r,a+j)) for j in range(b+1))
        return sum(bound(h) for h in k[1])/2
    first=sum(Q(abs(a1.get(k,0)-b1.get(k,0)),unit)*c1(k) for k in a1.keys()|b1.keys())
    second=sum(Q(abs(v),unit)*c1(k) for p in (a2,b2,b2) for k,v in p.items())
    return max(da,db),Q(first),Q(second),tuple(map(max,ca,cb))

def tail():
    v=Q(142,1000)
    z=1+2*v+2*v**4
    # Fourier concentration, pi < 22/7
    assert Q(22,7)*z*z < 8*(2*v)*Q(8,5)**2
    # Bound sum_{j>=0} (x+j) v^(x+j), 0<=x<=1.
    L=128
    for i in range(L):
        assert v**i*(Q(i+1,L)/(1-v)+v/(1-v)**2)**L < Q(32,100)**L
    # beta_2^400, beta_4^400. Raise to the fifth power.
    for w,b in ((1+2*v,44),(z,56)):
        assert (w/2)**2000 < Q(b,1000)**5 * v**446
    return Q(8,5*20)*Q(32,100)*(6*44+15*56)/10**6

def read_endpoint(name):
    def bad(x):
        raise ValueError('Integer data required',x)
    file=Path(__file__).resolve().parent/'data'/name
    obj=json.loads(gzip.decompress(file.read_bytes()),parse_float=bad,parse_constant=bad)
    params=dict(scale=10**17,rate=777,cut=223,cost=4,delta=12000000000000,margin=20000000000)
    assert all(obj[k]==v for k,v in params.items())
    for section in ('common','layer','linear','square'):
        assert all(type(x[0])==int and 1<=x[0]<=5 for x in obj[section])
    return obj

def check():
    M=400
    aa,bb=map(read_endpoint,('five-limit.json.gz','five-400.json.gz'))
    stats=[]
    d1=d2=Q(0)
    for r in range(1,6):
        residual,one,two,(paircut,quadcut)=pair(r,aa,bb,M)
        assert residual<=Q(1,10**9)
        d1+=one;d2+=two
        # Rounded values are for the human-readable report only.
        stats.append(dict(r=r,endpoint=float(residual),first=float(one),second=float(two),
                          pair=float(paircut),quad=float(quadcut)))
    assert d1<Q(36,1000) and d2<8
    correction=(Q(36,1000)/M+Q(8,M*M))/4
    bad=tail()
    assert Q(120,10**6)-Q(1,10**9)-correction-bad>Q(1,20000)
    # Fourth derivative estimate, using e>27/10 and sqrt(6)<49/20.
    assert 480<((21-4*Q(49,20)-3)*Q(27,10))**2
    assert Q(1,4)-Q(1,10**6)>Q(100,401)
    assert 4*Q(1,20000)>Q(21,2)*Q(401,100)**2/10**6
    return dict(minimum_m=M,dimensions=stats,correction=str(correction),tail=str(bad),
                lower_bound='1/20000',halfwidth='1/(1000 sqrt(m))')

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
