"""Independent checks of pressure derivatives, coding exponents and moderate deviations.
All sizes of the binary dictionaries and all binomial masses are integers.
Transcendental comparisons marked as such are numerical, not proof steps.
"""
from __future__ import annotations
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
from collections import defaultdict
import sys,math,json,hashlib

root=Path(__file__).resolve().parent
def log2d(x):return x.ln()/D(2).ln()

def derivatives():
    rng=Random(128245)
    close=D('1e-21')
    checks=0
    with localcontext() as ctx:
        ctx.prec=80
        for n in range(2,10):
            for r in range(1,5):
                # Rows may coalesce and some increments in a may be zero.
                ms=[D(rng.randrange(1,25)) for _ in range(n)]
                a=[D(0)]
                for j in range(r):
                    a.append(a[-1]+D(rng.randrange(int(j==0),11))/D(12))
                weights=[m/sum(ms) for m in ms]
                paths=[[i] for i in range(n)]
                parents=[]
                h=n
                for j in range(r):
                    slots=1 if j==r-1 else rng.randint(1,max(1,h-1))
                    g=[rng.randrange(slots) for _ in range(h)]
                    parents.append(g)
                    for v in paths:v.append(g[v[-1]])
                    h=slots
                L=[log2d(p) for p in weights]
                def psi(s):
                    v=dict(enumerate(L))
                    for j,g in enumerate(parents,1):
                        z=1+s*a[j]
                        kids=defaultdict(list)
                        for i,t in v.items():kids[g[i]].append(t)
                        v={u:(z*log2d(sum(D(2)**(x/z) for x in xs)) if z>0 else max(xs))
                           for u,xs in kids.items()}
                    return v[0]
                h=D('1e-13')
                f2,f1,f0,g1,g2=[psi(h*i) for i in (-2,-1,0,1,2)]
                estimates=[(g1-f1)/(2*h),(g1+f1-2*f0)/h**2,(g2-2*g1+2*f1-f2)/(2*h**3)]
                def cond(x,j,i):
                    return [k for k in range(n) if x[k][j]==x[i][j]]
                masses=[[sum(weights[k] for k in cond(paths,j,i)) for i in range(n)] for j in range(r)]
                J=[sum((a[j]-a[j+1])*log2d(m[i]) for j,m in enumerate(masses)) for i in range(n)]
                mu=sum(p*t for p,t in zip(weights,J))
                W=[x-mu for x in J]
                var=sum(p*w*w for p,w in zip(weights,W))
                correction=sum((a[j+1]-a[j])*sum(
                    weights[i]*(sum(weights[k]*W[k] for k in cond(paths,j,i))/mass[i])**2
                    for i in range(n)) for j,mass in enumerate(masses))
                cube=sum(p*w**3 for p,w in zip(weights,W))-3*correction/D(2).ln()
                predicted=[mu,D(2).ln()*var,D(2).ln()**2*cube]
                assert abs(f0)<D('1e-70')
                for x,y in zip(estimates,predicted):
                    assert abs(x-y)<close,(n,r,x,y)
                    checks+=1
    return checks

def compare_cost(probs,cover,cost,idx):
    # Single-letter and product upper bound:
    # sum of retained probabilities <= 2^(n psi(s)-s * G(A)).
    t=.5
    low=0
    for s in [-5.,-2.,-1.75,-1.,-.8,-.1,0.]:
        G={}
        for w,p in probs.items():G.setdefault(idx[w],[]).append(p)
        g=[(sum(p**(1/(1+t*s)) for p in ps)**(1+t*s) if 1+t*s>0 else max(ps)) for ps in G.values()]
        val=sum(q**(1/(1+s)) for q in g)**(1+s) if 1+s>0 else max(g)
        for mass,b in zip(cover,cost):
            assert mass<=val*b**(-s)+3.e-12
            low+=1
    return low

def verify_subsets():
    cases=0
    for weights,groups in [([4,3,3],[0,1,1]),([1,7,8],[0,0,1]),([1,2,3],[0,1,0])]:
        for n in (1,2):
            words=list(product(range(3),repeat=n))
            p={w:math.prod(weights[i]/sum(weights) for i in w) for w in words}
            idx={w:tuple(groups[i] for i in w) for w in words}
            covers=[];cost=[]
            for m in range(1,1<<len(words)):
                counts=defaultdict(int);mass=0.
                for i,w in enumerate(words):
                    if m >> i & 1:
                        counts[idx[w]]+=1
                        mass+=p[w]
                covers.append(mass)
                cost.append(sum(math.sqrt(u) for u in counts.values()))
            cases+=compare_cost(p,covers,cost,idx)
    return cases

def capacity_mass(n,delta):
    # R = 2 - 3 log2(3)/4, so the dictionary size is exact.
    assert n%4==0 and 2*n+delta>=0
    K=(1<<(2*n+delta))//(3**(3*n//4))
    assert 0<K<2**n
    # Accumulate from the most probable binary words without using a cdf.
    total=1<<(2*n)
    left=K
    ways=1
    score=0
    for k in range(n+1):
        score=3*score+min(ways,left)
        if left<=ways:
            mass=score*3**(n-k)
            assert 0<mass<total
            return mass,total,k
        left-=ways
        ways=ways*(n-k)//(k+1)
    raise AssertionError

def H(x):return -x*math.log2(x)-(1-x)*math.log2(1-x)

def exact_checks():
    curves=[]
    R=H(.25)
    var=.25*.75*math.log2(3.)**2
    sigma=math.sqrt(var)
    B=.25*.75*.5*math.log2(3.)**3-3*var/math.log(2)
    # All reported masses are computed as integer ratios with denominator 4^n.
    for m in [4,8,12,16,20,24,28,32,40]:
        n=m**3
        central,total,k=capacity_mass(n,0)
        rel=(central/total-.5)*2*sigma*math.sqrt(2*math.pi*n)/math.log2(n)
        ex=dict(n=n,central_offset_ratio=round(rel,7))
        for sign in [-1,1]:
            lam=sign*.25
            delta=sign*m*m//4
            c=R+delta/n
            mass,total,k=capacity_mass(n,delta)
            small=total-mass if sign>0 else mass
            low,high=1.e-10,.5
            for _ in range(80):
                x=.5*(low+high)
                if H(x)<c:low=x
                else: high=x
            x=(low+high)/2
            rate=x*math.log2(4*x)+(1-x)*math.log2((1-x)/.75)
            s=math.log2(3)/math.log2((1-x)/x)-1
            actual=math.log2(small)-2*n
            shifted_sigma=math.sqrt(x*(1-x))*math.log2((1-x)/x)
            shift=math.log2(n)/(2*shifted_sigma*math.sqrt(n))
            v=math.log(2)*abs(s)*shifted_sigma*math.sqrt(n)+sign*shift
            gauss=(v*v-shift*shift)/2+math.log(.5*math.erfc(v/math.sqrt(2)))
            mills=-n*rate-s*math.log2(n)/2+gauss/math.log(2)
            est=-n*rate-s*math.log2(n)/2-math.log2(math.log(2)*abs(s)*sigma*math.sqrt(2*math.pi*n))
            cubic=(-lam**2*m/(2*var)+B*lam**3/(6*var**3))/math.log(2)+math.log2(sigma/(abs(lam)*math.sqrt(2*math.pi*m)))
            ex['failure' if sign>0 else 'success']={
                'threshold_hamming_weight':k,
                'log2_mass':round(actual,7),
                'mass_numerator_sha256':hashlib.sha256(small.to_bytes((small.bit_length()+7)//8,'big')).hexdigest(),
                'ratio_to_shifted_normal':round(2**(actual-mills),7),
                'ratio_to_tilted_formula':round(2**(actual-est),7),
                'ratio_to_cubic_formula':round(2**(actual-cubic),7)}
        curves.append(ex)
    return curves

def main():
    assert not sys.flags.optimize
    ans={'derivatives':derivatives(),'subset_pressure_tests':verify_subsets(),
        'binary_source_P_1_is_one_quarter':exact_checks()}
    dest=root/'data'/'pressure.json'
    if '--write' in sys.argv:
        dest.write_text(json.dumps(ans,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        old=json.loads(dest.read_text(encoding='utf8'))
        def compare(x,y):
            if isinstance(x,dict):return x.keys()==y.keys() and all(compare(x[k],y[k]) for k in x)
            if isinstance(x,list):return len(x)==len(y) and all(compare(a,b) for a,b in zip(x,y))
            if isinstance(x,float):return abs(x-y)<2.e-6
            return x==y
        assert compare(ans,old)
    print('OK',ans['derivatives'],ans['subset_pressure_tests'])
    for v in ans['binary_source_P_1_is_one_quarter']:
        print(v['n'],v['central_offset_ratio'],*(v[k]['ratio_to_shifted_normal'] for k in ['success','failure']))
if __name__=='__main__':main()
