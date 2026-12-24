"""Reproduce checks for the entropy and spectrum notes. Standard Python, no network."""
from __future__ import annotations
import sys, math, json, hashlib
from itertools import product
from fractions import Fraction as F
from pathlib import Path
from statistics import NormalDist
from math import comb, log, log2, sqrt
from collections import Counter, defaultdict
from random import Random

root = Path(__file__).resolve().parent

def close(a,b,eps=2e-10):
    assert abs(a-b) <= eps*max(1,abs(a),abs(b)), (a,b)

def lean():
    out=[]
    for file,decls in [('Grouping',3),('GroupingBound',3),('GroupingSharp',4),
                       ('GroupingSmooth',5),('GroupingFixed',4),('GroupingEntropy',3),
                       ('SparseSelection',2),('SparseArithmetic',5),('TreeBudget',4),
                       ('LocalCoding',4),('StarPacking',3),('CoinBlocks',1),('CoinEnvelope',3)]:
        s=(root/'lean'/f'{file}.lean').read_bytes()
        info=(root/'data'/f'{file}.34.txt').read_text(encoding='utf8').splitlines()
        check=(root/'data'/f'{file}.34.replay.txt').read_text(encoding='utf8').strip()
        assert check=='replaying '+file
        assert b'sorry' not in s and b'admit' not in s
        runs=json.loads((root/'data'/'lean.json').read_bytes())
        pair=[v for v in runs if v['name']==file]
        assert len(pair)==2 and {v['mode'] for v in pair}=={'lean','replay'}
        assert all(v['rc']==0 and v['sha256']==hashlib.sha256(s).hexdigest() for v in pair)
        assert len(info)==decls
        axioms = "[propext, Quot.sound]" if file == "CoinBlocks" else "[propext, Classical.choice, Quot.sound]"
        assert all(z.endswith("depends on axioms: "+axioms) for z in info)
        out.append({'file':file,'bytes':len(s),'sha256':hashlib.sha256(s).hexdigest(),
                    'reported_theorems':[line.split("'")[1] for line in info]})
    return out

def trim(x,keep):
    res=[]
    for w in x:
        q=min(keep,w)
        res.append(q)
        keep-=q
    assert keep==0
    return res

def group(xs,B):
    return [sum(xs[i:i+B]) for i in range(0,len(xs),B)]

def partitions(n,k=None):
    if not n:
        yield []
        return
    for v in range(min(k or n,n),0,-1):
        for z in partitions(n-v,v):
            yield [v]+z

def coefficient(B,rho):
    h=rho/(1+rho)
    return (1/(B*(1-(1-B**(-h))**(1/h))))**rho

def grouping():
    m=9**6+3
    low=10**6
    extra=F(2,3)**5 * 12**6
    assert low-m>extra==393216
    cases=ratios=0
    for n in range(1,14):
        for p in partitions(n):
            for k in range(1,n+1):
                q=trim(p,k)
                for B in range(1,10):
                    z=group(q,B)
                    assert z==trim(group(p,B),k)
                    cases+=1
                    for rho in (0.2,.7,1,2,4,5):
                        d=rho+1
                        u=[v**(1/d) for v in q]
                        R=[v**(1/d) for v in z]
                        L=sum(u)
                        theta=B**(1/d-1)
                        assert sum(R)<=theta*L+(1-theta)*R[0]+1e-10
                        C=coefficient(B,rho)
                        assert (sum(R)**d-k)/L**d<=C+1e-10
                        assert (C<=(2/B)**rho+1e-12)==(theta+2**(1/d-1)>=1-1e-12)
                        ratios+=1
    # Asymptotically extremal vectors with one atom and B*n small entries
    tails=[]
    for B,rho in [(3,5),(12,1),(50,1),(5,2)]:
        d=1+rho
        k=B**(1/d-1)
        l=(1-k)**(1/(d-1))
        a=k*l/(1-l**d)
        C=coefficient(B,rho)
        vals=[]
        for nn in [10,1000,1000000]:
            x=(1-a)/(B*nn)
            heads=(a+x)**d+(B-1)*(x**d)
            s=heads+B*nn*(x**d)
            R=heads**(1/d)+nn*B**(1/d)*x
            ratio=(R**d-s)/(1+B*x)**d
            assert ratio<=C+1.e-10
            vals.append(ratio)
        assert abs(vals[-1]-C)<2e-5
        tails.append([B,rho,C,vals])
    return dict(exact_example={'mass':m,'left_minus_mass_lower':low-m,
                   'right_minus_mass':int(extra),'strict_gap_lower':str(F(low-m-extra,m))},
                exact_trim_identities=cases,finite_real_checks=ratios,sharpness=tails)

def multi(counts):
    n=0
    m=1
    for k in counts:
        n+=k
        m*=comb(n,k)
    return m

def types():
    # One finite nested example. Enumerate all fine words, count
    # the number of refinements above each projected word, compare with
    # multinomial quotients and verify independent digits by round trip.
    maps=[[0,1,2,3],[0,1,1,2],[0,0,0,1],[0,0,0,0]]
    total=0
    classes=0
    for n in range(1,7):
        words=defaultdict(list)
        for w in product(range(4),repeat=n):
            words[tuple(w.count(i) for i in range(4))].append(w)
        for c,ws in words.items():
            images=[{tuple(m[i] for i in w) for w in ws} for m in maps]
            expected=[multi([sum(c[i] for i in range(4) if m[i]==v) for v in set(m)]) for m in maps]
            assert [len(A) for A in images]==expected
            digits=[]
            for j in range(3):
                fib=defaultdict(set)
                for w in ws:
                    fib[tuple(maps[j+1][i] for i in w)].add(tuple(maps[j][i] for i in w))
                assert {len(a) for a in fib.values()}=={expected[j]//expected[j+1]}
                digits.append({w:k for group in fib.values() for k,w in enumerate(sorted(group))})
            seen={tuple(digits[j][tuple(maps[j][i] for i in w)] for j in range(3)) for w in ws}
            assert len(seen)==len(ws)==math.prod(expected[j]//expected[j+1] for j in range(3))
            total+=len(ws)
            classes+=1
    return {'types':classes,'words':total}

def entropy(ps):
    return -sum(p*log2(p) for p in ps if p)

def tree():
    # independent maximizer calculation from block sizes, and enumeration
    # of all ways of removing integer input labels for small cases
    cnt=0
    for t in [.1,.25,.5,2/3,.91]:
        for M in range(1,11):
            for hist in partitions(M):
                R=sum(x**t for x in hist)
                q=[x**t/R for x in hist]
                v=entropy(q)+t*sum(x*log2(k) for x,k in zip(q,hist))
                close(v,log2(R))
                best=[math.inf]*(M+1)
                for g in product(*(range(k+1) for k in hist)):
                    kept=sum(g)
                    best[kept]=min(best[kept],sum(i**t for i in g))
                for k,v in enumerate(best):
                    close(v,sum(i**t for i in trim(hist,k)))
                    cnt+=1
    return {'finite_optima':cnt}

def curve():
    # Formula (7) independently via direct differentiation of the
    # coefficient polynomials, including signed weights and repeated sums
    rng=Random(92065)
    tested=0
    for m in range(1,10):
        for _ in range(14):
            weights=[rng.randint(-9,9) for _ in range(m)]
            hist=defaultdict(Counter)
            for a in product([0,1],repeat=m):
                hist[sum(v*b for v,b in zip(weights,a))][sum(a)]+=1
            for p in (.07,.23,.43,.5,.84):
                u=p*(1-p)
                vs=[]
                for f in hist.values():
                    P=dP=ddP=L=M=0.
                    for k,c in f.items():
                        val=c*p**k*(1-p)**(m-k)
                        P+=val
                        L+=k*val
                        M+=k*k*val
                        dP+=val*(k/p-(m-k)/(1-p))
                        ddP+=val*(k*(k-1)/p**2-2*k*(m-k)/u+(m-k)*(m-k-1)/(1-p)**2)
                    vs.append((P,dP,ddP,L/P,M/P-(L/P)**2))
                for t in (.07,.25,.5,.91,1.,1.5,2.):
                    f=fp=fpp=a=b=v=0.
                    for P,dP,ddP,L,V in vs:
                        f+=P**t
                        fp+=t*P**(t-1)*dP
                        fpp+=t*(t-1)*P**(t-2)*dP**2+t*P**(t-1)*ddP
                        a+=P**t*L
                        b+=P**t*L**2
                        v+=P**t*V
                    direct=u*u/t*(fpp/f-(fp/f)**2)
                    M=a/f
                    formula=v/f+t*(b/f-M**2)-m*u-(1-2*p)*(M-m*p)
                    close(formula,direct)
                    tested+=1
    return {'moment_identity_checks':tested}

def guess_moment(n,bias,eps=F(1,5),D=F(1,8)):
    """Exact optimal first guessing moment for binary side information.
    Y is fair. X is zero on Y=0 and Bernoulli(bias) on Y=1.
    Every conditional guess covers floor(2^(nD)) points. We use nD integral.
    """
    assert bias<=F(1,2) and (n*D).denominator==1
    B=1<<int(n*D)
    den=(2*bias.denominator)**n
    # For a fixed observed active count k, patterns of weight j have
    # a common cost, and form one consecutive range of conditional ranks.
    groups=[]
    a,b=bias.numerator,bias.denominator
    for k in range(n+1):
        r=0
        base=comb(n,k)*b**(n-k)
        for j in range(k+1):
            num=base*(b-a)**(k-j)*a**j
            s=r+comb(k,j)
            groups.append((r,s,num))
            r=s
    assert sum((s-r)*num for r,s,num in groups)==den
    keep=1-eps
    def covers(t):
        return sum(max(0,min(s,t*B)-r)*num for r,s,num in groups)
    lo,hi=0,1<<n
    while hi-lo>1:
        m=(hi+lo)//2
        if covers(m)*keep.denominator>=keep.numerator*den:hi=m
        else:lo=m
    # Optimality follows by dominating every prefix success probability
    # with the conditional top kB mass. Randomize once at the last table.
    def prefix(t):
        l,r=divmod(t,B)
        return (l*(l+1)//2)*B+r*(l+1)
    target=keep*den
    mass=covers(lo)
    assert mass<target<=covers(hi)
    cost=sum((prefix(min(lo*B,s))-prefix(min(lo*B,r)))*num for r,s,num in groups)
    exact=(cost+(target-mass)*hi)/den
    h=entropy([float(bias),float(1-bias)])
    V=float(bias*(1-bias))*log2(float((1-bias)/bias))**2/2
    U=V+h*h/4
    z=NormalDist().inv_cdf(float(keep))
    pred=(h/2-float(D))*n+sqrt(n*U)*z-(1 if V>0 else .5)*log2(n)
    actual=log2(exact.numerator)-log2(exact.denominator)
    return {'n':n,'bias':str(bias),'exact':str(exact),'log2':round(actual,9),
            'three_terms':round(pred,9),'difference':round(actual-pred,9)}

def main():
    assert not sys.flags.optimize
    res={'lean':lean(),'grouping':grouping(),'types':types(),'smoothing':tree(),'curvature':curve(),
         'guessing':[guess_moment(n,p) for p in [F(1,2),F(1,4)] for n in [16,32,64,128]]}
    text=json.dumps(res,indent=2,ensure_ascii=False)+'\n'
    out=root/'data'/'audit.json'
    if '--write' in sys.argv:out.write_text(text,encoding='utf8',newline='\n')
    else:
        old=json.loads(out.read_text(encoding='utf8'))
        for a,b in zip(old['grouping']['sharpness'],res['grouping']['sharpness']):
            for u,v in zip(a[3],b[3]):close(u,v)
            close(a[2],b[2])
        for c in [old,res]:c['grouping'].pop('sharpness')
        for a,b in zip(old['guessing'],res['guessing']):
            for key in ['log2','three_terms','difference']:close(a.pop(key),b.pop(key),1e-8)
        assert old==res
    print('OK',res['grouping']['exact_trim_identities'],res['grouping']['finite_real_checks'],
          res['types'],res['smoothing'],res['curvature'])
if __name__=='__main__': main()
