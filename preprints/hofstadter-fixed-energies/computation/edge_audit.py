"""Exact checks for the critical almost Mathieu horizontal slice at every rational edge energy.
Python 3.10+, standard library only. No floating point or numerical spectra.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import gcd
import json
if not __debug__:
    raise RuntimeError('Keep assertions on')

def trim(p):
    while p and not p[-1]:p.pop()
    return p

def monic_divmod(a,b):
    # Dense polynomial, constant term first.
    a=trim(list(a))
    assert b and b[-1]==1
    c=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        u=len(a)-len(b)
        v=a[-1]
        c[u]=v
        for j,f in enumerate(b):a[u+j]-=v*f
        trim(a)
    return trim(c),a

@lru_cache(None)
def phi(q):
    p=[-1]+[0]*(q-1)+[1]
    for j in range(1,q):
        if not q%j:
            p,r=monic_divmod(p,phi(j))
            assert not r
    assert p[-1]==1 and len(p)-1==sum(gcd(j,q)==1 for j in range(q))
    return tuple(p)

def words(n0,terms):
    # U^a V^b, with V U = z U V, z a primitive n0-th root at flux 1/n0.
    coeff=Counter()
    for n,c in terms:
        for s in product(((1,0),(-1,0),(0,1),(0,-1)),repeat=n):
            a=b=t=0
            for i,j in s:t+=b*i;a+=i;b+=j
            coeff[a,b,t]+=c
    # If n0=5, the linear coefficient contains -5(z+z^-1).
    # It is constant in the comparison as flux varies, so contributes
    # nothing to the derivative bound.
    sums=Counter()
    for (a,b,t),c in coeff.items():sums[a,b,t%n0]+=c
    if n0==5:
        for a,b in ((1,0),(-1,0),(0,1),(0,-1)):
            sums[a,b,1]-=5
            sums[a,b,n0-1]-=5
    for i,j in [(n0,0),(-n0,0),(0,n0),(0,-n0)]:sums[i,j,0]-=1
    for i in range(-n0,n0+1):
        for j in range(-n0,n0+1):
            assert not monic_divmod([sums[i,j,t] for t in range(n0)],phi(n0))[1]
    cost=sum(abs(k*c) for (i,j,k),c in coeff.items())
    return cost

def disc(q,E):
    # Monodromy at phase zero in Z[z]/(z^q-1), transfer from j=0 to q-1.
    unit=[1]+[0]*(q-1)
    a,b,c,d=unit,[0]*q,[0]*q,unit
    def apply(j,u,v):
        return [E*u[k]-u[k-j]-u[(k+j)%q]-v[k] for k in range(q)]
    for j in range(q):a,b,c,d=apply(j,a,c),apply(j,b,d),a,b
    return [x+y+2*z for x,y,z in zip(a,d,unit)]

def small():
    # q=5 normalized coefficient of E equals 15-5(z+z^-1).
    for q in range(1,6):
        for E in range(-3,4):
            coeff={1:E,2:E*E-4,3:E**3-6*E,4:E**4-8*E*E+4,
                   5:E**5-10*E**3+15*E}[q]
            a=disc(q,E)
            a[0]-=coeff
            if q==5:
                a[1]+=5*E
                a[-1]+=5*E
            assert not monic_divmod(a,phi(q))[1],(q,E)
    # use |E| blocked by q=3 on 1..1.5, by q=4 on 1.5..sqrt(6),
    # and by q=5 on sqrt(6)..sqrt(201/25), then by q=2.
    assert max(x**3-6*x for x in (Q(1),Q(3,2)))<-4
    assert max(y*y-8*y+4 for y in (Q(9,4),Q(6)))<-4
    assert Q(11,5)**2<5 and 15-Q(5,2)*(Q(11,5)-1)==12
    assert max(y*y-10*y+12 for y in (Q(6),Q(201,25)))<-Q(15,4)
    assert Q(12,5)**2<6 and Q(12,5)*Q(15,4)==9 and Q(201,25)-4==4+Q(1,25)
    assert 3**2*1000**3<100000**2
    assert 2**3*3**3<=(2*1*2)**4 and 5**3<4**4

def bound(q,s):
    if s==2:
        p=q//2
        if q%2==0:p+=1 if p%2==0 else 2
    elif s==3:
        if q%3==1:p=(q-1)//3
        elif q%3==2:p=(q+1)//3
        else:
            p=q//3
            p+=-1 if p%3==2 else 1
    elif q%2:
        p=(q+(1 if q%4==3 else -1))//4
    elif q%4:
        p=q//4
        if p%2==0:p+=1
    else:
        p=q//4
        p+=1 if p%2==0 else 2
    assert gcd(p,q)==1 and abs(s*p-q)<=s*(1 if s==3 else 2)
    return p

def run():
    small()
    costs=[words(2,[(2,1),(0,-4)]),words(3,[(3,1),(1,-6)]),
           words(4,[(4,1),(2,-8),(0,4)])]
    costs.append(words(5,[(5,1),(3,-10),(1,15)]))
    assert costs==[4,32,168,752]
    for k,m in zip(costs,[Q(1,25),1,4,5]):
        assert Q(44,7)*k/1000<m
    bounds={}
    for e,s,margin in ((1,3,1),(2,4,8),(3,2,1),(4,2,8)):
        upper=Q(44,7)*costs[s-2]*(1 if s==3 else 2)/margin
        bounds[e]=(upper.numerator-1)//upper.denominator
    assert list(bounds.values())==[201,263,50,6]
    out={}
    for E in range(-4,5):
        if E==0:continue
        edges=[]
        for q in range(1,bounds[abs(E)]+1):
            a=disc(q,E)
            rem=monic_divmod(a,phi(q))[1]
            if rem in ([4],[-4]):edges.append([q,rem[0]])
        out[str(E)]=edges
    assert out['-2']==[[3,4],[8,4]]
    assert out['2']==[[3,-4],[8,4]]
    for e in (-3,-1,1,3):assert out[str(e)]==[]
    assert out[str(4)]==[[1,4]] and out[str(-4)]==[[1,-4]]
    for s in range(2,5):
        for q in range(1,100001):bound(q,s)
    return dict(critical_amplitude=2,word_costs=costs,max_denominators=bounds,
                chambers_formula_tests=35,checked_denominators=2*sum(bounds.values()),
                edge_denominator_and_value=out)

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
