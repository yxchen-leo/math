"""Small independent audits for the projection lemma. Run with python -B."""
from __future__ import annotations
import json
from pathlib import Path
import sys
from fractions import Fraction as F
from itertools import product
from math import log2
from random import Random

rng=Random(59843)
root=Path(__file__).resolve().parent

def entropy(w):
    return -sum(t*log2(t) for t in w if t>0)

def gibbs(paths,a):
    if not a:return 0.,{x:1. for x in paths}
    groups={}
    for x,y in paths.items():
        groups.setdefault(y[-1],{})[x]=y[:-1]
    t=a[-1]
    kids=[gibbs(g,a[:-1]) for g in groups.values()]
    z=sum(2**(g/t) for g,w in kids)
    return t*log2(z), {x:(2**(g/t)/z)*p for g,w in kids for x,p in w.items()}

def objective(paths,a,w):
    h=0.
    for j,(l,r) in enumerate(zip([0.]+a,a)):
        marginal={}
        for x,p in w.items():
            y=paths[x][j]
            marginal[y]=marginal.get(y,0.)+p
        h+=(r-l)*entropy(marginal.values())
    return h

def subsets(A):
    for x in product((0,1),repeat=len(A)):
        yield {z for i,z in zip(x,A) if i}

def check():
    assert not sys.flags.optimize
    cases=subs=draws=kept_rows=entries=0
    for n in range(2,5):
        for r in range(1,4):
            for d in (0,1,2,3):
                for q in (1,4):
                    k=4**d-1
                    p=F(r,r+k)
                    for mode in range(3):
                        a=([.23,.55,1.] if mode==0 else [.2,.2,.2] if mode==1 else [.5,.51,1.2])[:r]
                        layers=[list(range(n))]
                        for j in range(1,r):
                            b=sorted(set(layers[-1]))
                            u={i:rng.randrange(len(b)) for i in b}
                            layers.append([u[i] for i in layers[-1]])
                        labels=[(j,y) for j,g in enumerate(layers) for y in sorted(set(g))]
                        paths={x:tuple(layer[x] for layer in layers) for x in range(n)}
                        g,w=gibbs(paths,a)
                        assert abs(g-objective(paths,a,w))<1.e-11
                        for S in subsets(list(paths)):
                            if not S: continue
                            h,_=gibbs({x:paths[x] for x in S},a)
                            gamma=sum(w[x] for x in S)
                            z=objective(paths,a,{x:w[x]/gamma for x in S})
                            assert h+1.e-11>=z>=g+a[-1]*log2(gamma)-1.e-11
                            subs+=1
                        coords=list(product(*[sorted(set(g)) for g in layers]))
                        pathkeys={x:set(enumerate(y)) for x,y in paths.items()}
                        forbidden={x:set() for x in paths}
                        rows={}
                        for x,y in paths.items():
                            # Sign changes and arbitrary multiples of the modulus are allowed.
                            two=2**d
                            rem=rng.choice([-1,0,1])*rng.randrange(0,two)
                            residual={y:rem}
                            budget=two**2-rem**2-1
                            others=[b for b in coords if b!=y]
                            rng.shuffle(others)
                            for b in others[:rng.randint(0,min(budget,len(others)))]:
                                residual[b]=rng.choice((-1,1))
                                forbidden[x].add(next((j,v) for j,v in enumerate(b) if v!=y[j]))
                            assert sum(v*v for v in residual.values())<4**d and len(forbidden[x])<=k
                            Z={b:int(b==y)-F(residual.get(b,0),two)-2**q*rng.randint(-30,30) for b in coords}
                            c=1-F(rem,two)
                            assert 0<c<2 and c.numerator%2==1
                            rows[x]={b:v*c.denominator for b,v in Z.items()}
                        # Enumerate every set of selected coordinates. Use integer probability weights.
                        den=(r+k)**len(labels)
                        masses=[0]*n
                        best=0.
                        total=0
                        for selected in subsets(labels):
                            weight=r**len(selected)*k**(len(labels)-len(selected))
                            total+=weight
                            draws+=1
                            B=[x for x in paths if pathkeys[x]<=selected and not (forbidden[x]&selected)]
                            if B:best=max(best,sum(w[x] for x in B))
                            for x in B:
                                masses[x]+=weight
                                kept_rows+=1
                                for b,z in rows[x].items():
                                    if all(tup in selected for tup in enumerate(b)):
                                        assert z.denominator==1 and z%2==int(b==paths[x])
                                        entries+=1
                        assert total==den
                        assert all(F(v,den)==p**r*(1-p)**len(forbidden[x]) for x,v in enumerate(masses))
                        assert min(F(v,den) for v in masses)>=p**r*(1-p)**k
                        assert best+1.e-12>=float(p**r*(1-p)**k)
                        cases+=1
    return dict(models=cases,variational_subsets=subs,projections=draws,retained_rows=kept_rows,
                checked_integer_parities=entries)

if __name__=='__main__':
    result=check()
    path=root/'data'/'sparse.json'
    if '--write' in sys.argv:
        path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
    else:assert result==json.loads(path.read_text(encoding='utf8'))
    print('OK',result)
