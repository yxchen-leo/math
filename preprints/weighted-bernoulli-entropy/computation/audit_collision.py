"""Finite regression checks for 平均碰撞与曲率.md. Python >=3.10, no -O.
These checks do not replace the dimension-free proof in the text.
All inputs, counts and log enclosures are rational.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
import json
from audit_kernel import loglo

if not __debug__:
    raise RuntimeError('assertions must be enabled')

@lru_cache(None)
def log_bounds(x):
    return loglo(x), -loglo(1/x)

def term(coef, x):
    a,b = log_bounds(x)
    return (coef*a,coef*b) if coef>=0 else (coef*b,coef*a)

def check_families(m):
    # Nonempty supports of any size, including singleton supports.
    n = 2**m-1
    tests = 0
    for mask in range(1<<n):
        family = [i+1 for i in range(n) if mask>>i&1]
        D = max((v.bit_count() for v in family),default=0)
        nb = 0
        for i in range(m):
            for j in range(i):
                x,y = 1<<i,1<<j
                def f(z):
                    return int(any(not (s&z) for s in family))
                B = f(0)-f(x)-f(y)+f(x|y)
                assert B in {-1,0,1}
                if B==1:
                    assert all(s&x and s&y for s in family) and family
                if B==-1:
                    assert not (f(x|y) or not f(x) or not f(y))
                nb += 2*abs(B)
        assert nb<=2*D**2
        tests+=1
    return tests

def profile(w):
    m=len(w)
    outputs=defaultdict(list)
    for x in range(1<<m):
        outputs[sum(a for i,a in enumerate(w) if x>>i&1)].append(x)
    counts=Counter((x^y).bit_count() for F in outputs.values() for x in F for y in F if x!=y)
    nd=Counter(sum(map(abs,v)) for v in product((-1,0,1), repeat=m)
               if any(v) and sum(x*y for x,y in zip(v,w))==0)
    assert counts==Counter({d:n*2**(m-d) for d,n in nd.items()})
    C={d:Q(n,2**m) for d,n in counts.items()}
    assert sum(C.values())+1==Q(sum(len(f)**2 for f in outputs.values()),2**m)
    return outputs,C

def test(w,F,C,j,k):
    # p = j^2 / (j^2+k^2) gives rational rho.
    p=Q(j*j,j*j+k*k); q=1-p; u=p*q
    rho=Q(2*j*k,j*j+k*k)
    m=len(w)
    weight=[p**x.bit_count()*q**(m-x.bit_count()) for x in range(1<<m)]
    def scores(x):
        return [int((x>>i)&1)-p for i in range(m)]
    g0=V=Q(0)
    hlogs=defaultdict(Q); flogs=defaultdict(Q)
    for f in F.values():
        M=sum(weight[x] for x in f)
        s1=s2=v2=Q(0)
        for x in f:
            a=scores(x); v=weight[x]; d=sum(a)
            s1+=v*d; v2+=v*d*d
            second=v*(d*d-sum(b*b for b in a))/u
            s2+=second
            flogs[M/v]+=second
            # Sum over i != j using the four deletion terms.
            if len(f)>1:
                for i in range(m):
                    for l in range(i):
                        h=2*v*a[i]*a[l]/u
                        for bit,sg in [(0,1),(1<<i,-1),(1<<l,-1),((1<<i)|(1<<l),1)]:
                            mass=sum(weight[y] for y in f if not (x^y)&bit)
                            flogs[mass/v]-=sg*h
        g0+=s1*s1/(u*M)
        hlogs[M]+=s2
        V+=(v2-s1*s1/M)/u
    assert g0+V==m
    assert all(not c or r==1 for r,c in flogs.items())
    # The two forms for log terms differ by an affine function of the input count.
    l=h=Q(0)
    for r,c in hlogs.items():
        a,b=term(c,r)
        l+=a; h+=b
    tails=[sum(c*rho**d for d,c in C.items() if d>=s) for s in range(1,m+1)]
    def U(c):
        return sum((2*s+1)*min(c,q0) for s,q0 in enumerate(tails))
    Lhi=log_bounds(1+Q(tails[0]))[1]
    B1=8*max(p,q)**2*U(Lhi)/rho**2
    B2=U(2)/rho**2
    if not C:
        # For a bijection log(v_p) has exactly zero coefficient.
        assert l<=0<=h and g0==m and B1==B2==0
    else:
        assert max(h,-l)<=B1,(w,p,h,-l,B1)
        assert V<=B2
    assert B1+B2<=9*sum(d*d*c*rho**(d-2) for d,c in C.items())

def family(a):
    b=2**a; d=2*a; m=b*(d+1)+1
    # Count directions of the exceptional coordinates by k and their signed sum.
    moment=Q(0)
    for k in range(1,b+1):
        count=comb(b,k)*comb(k,k//2)*(1+k%2)
        size=k*(d+1)+(k%2)
        moment+=Q(size**2*count,2**size)
    assert moment<Q(2*(d+2)**2,b)
    assert 9*moment<m
    return dict(groups=b,bits=m,representations=comb(b+1,b//2),
                sufficient_bound_numerator=18*(d+2)**2,denominator=b)

if __name__=='__main__':
    models=[(1,), (1,2,4), (1,-1), (1,1,2), (1,1,-2,3,4),
            (1,2,-3,-4,5), (-1,1,1,-1,1,-1), (1,2,4,8,16,31),
            (1,2,3,4,5,6,7), (1,3,4,-3,-4,5,-2,1)]
    probs=[(1,1),(1,2),(1,3),(4,1),(3,4),(1,10)]
    for w in models:
        F,C=profile(w)
        for j,k in probs:
            test(w,F,C,j,k)
    print(json.dumps(dict(checks='passed',families=check_families(4),
                          derivative_cases=len(models)*len(probs),
                          examples=[family(a) for a in range(4,10)])))
