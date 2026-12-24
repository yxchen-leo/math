"""Reproduce the two supporting lines and the Bernoulli(1/3) example.

Integer or rational arithmetic is used for every bound on a finite
block and for deciding which side of the mass threshold a set lies.
Asymptotic constants use outward-rounded interval arithmetic. The finite-
length log costs are diagnostics. No network, third-party modules or Lean.
"""
from __future__ import annotations
from fractions import Fraction as Q
from functools import lru_cache
from math import sqrt, log, log2, floor, ceil, fsum
from pathlib import Path
import sys, json

root = Path(__file__).resolve().parent
scale = 10**9


def cubic(m, l, k):
    return Q(2)**(1+m) * (1-Q(2)**-k) * (2**l-1)**2


def envelope_check():
    # For each row use the open interval (j*10^-12,(j+1)*10^-12).
    endpoints = [(-3,7,3821543076854), (-3,8,3826551658047),
                 (-2,8,4821152982484), (-2,9,4824302005575)]
    eps = Q(1,10**12)
    for m,k,j in endpoints:
        assert (j*eps)**3 < cubic(m,4,k) < ((j+1)*eps)**3
    f7,f0,f1,f9 = [j*eps for m,k,j in endpoints]
    data=[]
    for branch in (0,1):
        pivots = {(11,4,7), (12,4,9), (11+branch,4,8)}
        if branch == 0:
            g,a,v = 956637915,248185441,5008581
            G,L = f0/4,(f7+f9-2*f0)/4
        else:
            g,a,v = 956173025,249115220,3149023
            G,L = (f7+f9-f1)/4,(2*f1-f7-f9)/4
        assert g-1 < (G-eps)*scale and (G+eps)*scale < g
        assert a < (L-eps)*scale and (L+eps)*scale < a+1
        assert v < (4*G-f7-5*eps)*scale and (4*G-f7+5*eps)*scale < v+1
        def V(m):
            return {-2:v,-1:25000000,0:180000000,1:350000000,
                    2:520000000,3:780000000}.get(m,0 if m < -2 else 1140000000)
        tested=tight=pairs=easy=0
        for n in range(32):
            for l in range(1,n+2):
                pairs+=1
                m=n-6-2*l
                d=m+l-1
                rough=l*(957000000+(248000000 if d<0 else 250000000)*d)
                rough+=0 if m < -2 else 1140000000
                easy+=Q(max(0,rough),scale)**3<=cubic(m,l,1)
                for k in range(1,max(1,n-3)+1):
                    tested+=1
                    if (n,l,k) in pivots:
                        tight+=1
                        continue
                    val=l*(g+a*d+max(0,d))+V(m)+(m==-2)-V(m+2*l-k)
                    assert Q(max(0,val),scale)**3 < cubic(m,l,k)
        assert tested==9348 and tight==3 and pairs==528 and easy==484
        data.append(dict(branch=branch,pairs=pairs,coarse_bound_suffices=easy,
                         triples=tested,symbolic_equalities=tight,
                         strict_inequalities=tested-tight))
    assert 256 > 33*7+Q(114,100)
    assert Q(34*29,33*28)<Q(5,4) and Q(5,4)**3<2
    return data


# Independent outward-rounded real arithmetic, on a lattice of mesh 10^-86.
# In particular, no libm special function is used in these enclosures.
from math import isqrt
P = 10**86


class I:
    __slots__=('lo','hi')
    def __init__(self,lo,hi):
        assert type(lo)==type(hi)==int and lo<=hi
        self.lo=lo
        self.hi=hi
    def __add__(self,other):
        b=iv(other)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,other):
        return self+(-other)
    def __rsub__(self,other):
        return -self+other
    def __mul__(self,other):
        if type(other)==int and other>=0:
            return I(self.lo*other,self.hi*other)
        b=iv(other)
        v=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(v)//P,-(-max(v)//P))
    __rmul__=__mul__
    def __truediv__(self,other):
        if type(other)==int:
            assert other>0
            return I(self.lo//other,-(-self.hi//other))
        b=iv(other)
        assert b.lo>0
        return self*I(P*P//b.hi,-(-P*P//b.lo))
    def __rtruediv__(self,other):
        return iv(other)/self
    def pos(self):
        return I(max(0,self.lo),max(0,self.hi))
    def root(self,n=2):
        assert self.lo>=0 and n in (2,3)
        def lower(t):
            if n==2:
                return isqrt(t*P)
            t*=P*P
            a,b=0,1<<((t.bit_length()+2)//3)
            while b-a>1:
                m=(a+b)//2
                if m**3<=t:a=m
                else:b=m
            assert a**3<=t<b**3
            return a
        return I(lower(self.lo),lower(self.hi)+1)
    def strings(self,digits=11):
        unit=P//10**digits
        def show(m):
            head,tail=divmod(abs(m),10**digits)
            return ('-' if m<0 else '')+str(head)+'.'+str(tail).zfill(digits)
        return [show(self.lo//unit),show(-(-self.hi//unit))]


def iv(x):
    if type(x)==I:return x
    assert type(x) in (int,Q,str)
    t=Q(x)*P
    return I(floor(t),ceil(t))


def atan_inv(k):
    # Alternating series including 92 terms, then bracket by the next term.
    r=sum((iv((-1)**j)/((2*j+1)*k**(2*j+1)) for j in range(92)),iv(0))
    return r+I(0,(iv(1)/(185*k**185)).hi)


def natural(x):
    y=(x-1)/(x+1)
    assert -2*P<=5*y.lo and 5*y.hi<=2*P
    w=y*y
    # 140 terms of the atanh expansion. The tail is below 10^-100.
    assert 2*Q(2,5)**281/(281*(1-Q(4,25))) < Q(1,10**100)
    ans=iv(0)
    for i in range(139,-1,-1):
        ans=ans*w+iv(1)/(2*i+1)
    return 2*y*ans+I(-1,1)


def gauss_tail(x,pival):
    """erfc(sqrt(x)); x is nonnegative."""
    assert x.lo>=0
    if x.hi==0:return iv(1)
    if x.lo>=48*P:
        # erfc(t) <= exp(-t^2) for t >= 0. Use ln(2) < 7/10.
        return I(0,(iv(1)/2**68).hi)
    assert x.hi<=49*P
    term=sm=iv(1)
    for j in range(1,231):
        term=-(term*x)/j
        sm=sm+term/(2*j+1)
    # Integrated Taylor remainder is bounded by the first omitted absolute term.
    nxt=(term*x)/(231*463)
    assert nxt.lo>=0
    ans=1-2*(x/pival).root()*(sm+I(-nxt.hi,nxt.hi))
    return I(max(0,ans.lo),min(P,ans.hi))


def certified_constants():
    ln2=natural(iv(2))
    assert ln2.hi*10<7*P
    pival=16*atan_inv(5)-4*atan_inv(239)
    assert 314159*P<100000*pival.lo<=100000*pival.hi<314160*P
    cube=lambda m,k:iv(cubic(m,4,k)).root(3)
    c=cube(-3,8)/4
    e=(cube(-3,7)+cube(-2,9))/8
    alpha=2*(e-c)
    beta=2*(cube(-2,8)/4-e)
    width=3*natural(beta/alpha)/ln2
    assert 0<width.lo<=width.hi<P//10
    share=iv(3).root()
    fac=1/(share*(4*pival/9).root().root())
    def expected(t,plus):
        # Start at r=1. Subtract all downward jumps, including those
        # whose thresholds are already above t. Each weight has its own variance.
        assert -P<t.lo<=t.hi<P
        r=iv(1)
        coef=iv(2) if plus else cube(-2,8)/4
        for k in range(0,-401,-1):
            if plus:
                b=iv(Q(2)**(k+1)).root()
                cuts=[(iv(k),1,(iv(2).root()-1)*b)]
            else:
                b=iv(Q(2)**k).root(3)
                cuts=[(width+k,2,beta*b/2),(iv(k),2,alpha*b/2)]
            for at,step,amount in cuts:
                zsq=(t-at).pos()*ln2
                zsq=zsq/2 if plus else (2*zsq)/9
                r=r-gauss_tail(5*zsq/2,pival)/step
                coef=coef-amount*gauss_tail(3*zsq/2 if plus else zsq,pival)
        # The remaining probability in jump k is at most 2^(-(|k|-2)/5).
        # Group in fives. Both omitted sums are nonnegative and at most
        # 10*2^-79, since the jumps for each negative k total <= 1.
        tail=I(-(iv(10)/2**79).hi,0)
        return r+tail,(coef+tail)*(fac if plus else 1/iv(2).root())
    results={}
    vals=[]
    for plus,ts in [(True,('-0.611989236873','-0.611989236871')),
                    (False,('0.159740349853','0.159740349856'))]:
        r1,w1=expected(iv(ts[0]),plus)
        r2,w2=expected(iv(ts[1]),plus)
        assert 5*r1.hi < -3*P < 5*r2.lo
        w=I(w1.lo,w2.hi)
        val=(2 if plus else 3)*natural(w)/ln2
        vals.append(val)
        results['plus' if plus else 'minus']=dict(T=ts,lower_mean=r1.strings(15),
            upper_mean=r2.strings(15),W=w.strings(),constant=val.strings())
    gap=vals[1]-vals[0]
    assert iv('-1.389990699').hi<=gap.lo<=gap.hi<=iv('-1.389990698').lo
    results['gap']=gap.strings()
    results['shift_width']=width.strings()
    return results


def finite(n):
    # Construct two different, feasible sets. For the minus model choose
    # 4-wide plateaus near the mean and alternate the two offsets.
    # Floating point selects a shape. The mass test and the pool-adjacent-
    # violations step use integers. Neither shape is asserted optimal at n.
    B=[1]
    for i in range(1,n+1):B.append(B[-1]*(n+1-i)//i)
    target=9**n
    prefix=[0]
    pmass=[0]
    for i,x in enumerate(B):
        prefix.append(prefix[-1]+x)
        pmass.append(pmass[-1]+(x<<(n-i)))
    assert pmass[-1]**2==target and prefix[-1]==1<<n
    data={'n':n}
    reference=3*n*log2(3)-2*n
    const=[]
    for plus in (True,False):
        width=1 if plus else 4
        # The block center is measured in standard deviations.
        start=max(0,ceil(n/3-4*sqrt(2*n/9)))
        stop=min(n+1,floor(n/3+4*sqrt(2*n/9))+1)
        stop=start+width*((stop-start)//width)
        fixed=[]
        active=[]
        def amount(j,k):
            return (B[j]<<(n-j))*pmass[k+1]
        for j in range(n+1):
            if j<start or j>=stop:
                k=n-2*j
                if k>=0:fixed.append((k,B[j],amount(j,k)))
        base=sum(v for i,m,v in fixed)
        for idx,j in enumerate(range(start,stop,width)):
            # 3*(j+(width-1)/2)-n, multiplied by two
            zsq=(6*j+3*(width-1)-2*n)**2/(8*n)
            offset=(2 if plus else 4.5)*zsq/log(2)
            if not plus and idx%2==0:offset+=0.01618404265758
            mult=sum(B[j:j+width])
            mass=sum(B[t]<<(n-t) for t in range(j,j+width))
            active.append((n-2*j-(width-1),offset,mult,mass))
        @lru_cache(None)
        def rowmass(idx,k):
            return active[idx][-1]*pmass[k+1]
        def shape(T,keep=False):
            mass=base
            rows=[(k,m) for k,m,v in fixed] if keep else []
            for idx,(i,d,m,w) in enumerate(active):
                k=min(n,max(-1,i+ceil(T-d)))
                mass+=rowmass(idx,k)
                if keep and k>=0:rows.append((k,m))
            return mass,rows
        lo,hi=-1.,1.
        while shape(lo)[0]*2>=target:lo*=2
        while shape(hi)[0]*2<target:hi*=2
        for _ in range(32):
            t=(lo+hi)*.5
            if shape(t)[0]*2<target:lo=t
            else:hi=t
        m,rows=shape(hi,True)
        assert shape(lo)[0]*2<target<=2*m
        assert 2*sum(w*pmass[k+1] for i,d,mult,w in active
                     for k in [min(n,max(-1,i+ceil(hi-d)))])+2*base==2*m
        rowmass.cache_clear()
        D=2 if plus else 3
        if plus:
            lg=[log2(y)+.5*log2(prefix[i+1]) for i,y in rows]
        else:
            # Descending X cutoff, ascending Y index after reordering.
            cols={}
            for i,y in rows:cols[i]=cols.get(i,0)+y
            ind=sorted(cols,reverse=True)+[-1]
            groups=[]
            for i,j in zip(ind,ind[1:]):
                x=prefix[i+1]-prefix[j+1]
                y=cols[i]
                assert x>0 and y>0
                while groups and groups[-1][0]*y<=x*groups[-1][1]:
                    r,c=groups.pop()
                    x+=r
                    y+=c
                groups.append((x,y))
            assert sum(x for x,y in groups)==prefix[ind[0]+1]
            assert sum(y for x,y in groups)==sum(cols.values())
            lg=[(log2(x)+2*log2(y))/3 for x,y in groups]
        top=max(lg)
        cost=D*(top+log2(fsum(2.**(v-top) for v in lg)))
        c=cost-reference+(log2(n)/2 if plus else 0)
        const.append(c)
        data['plus' if plus else 'minus']=dict(mass=round(m/target,12),
            cost_constant=round(c,9),shift=round(hi,9))
    data['residual_gap']=round(const[1]-const[0],9)
    return data


def main():
    if not __debug__:raise ValueError('assertions must be enabled')
    checks=envelope_check()
    ci=certified_constants()
    print('Finite blocks and intervals OK',checks,ci['gap'],flush=True)
    examples=[]
    for n in (64,128,256,512,1024,2048,4096,8192,16384):
        entry=finite(n)
        examples.append(entry)
        print(n,entry['plus']['cost_constant'],entry['minus']['cost_constant'],
              entry['residual_gap'],flush=True)
    dest=root/'data'/'coin.json'
    result=json.loads(json.dumps(dict(checks=checks,intervals=ci,examples=examples)))
    if '--write' in sys.argv:
        dest.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        stored=json.loads(dest.read_bytes())
        assert stored['checks']==checks and stored['intervals']==result['intervals']
        assert len(stored['examples'])==len(examples)
        for a,b in zip(stored['examples'],examples):
            assert a['n']==b['n']
            for side in ('plus','minus'):
                for k in ('mass','cost_constant','shift'):
                    assert abs(a[side][k]-b[side][k]) < 1e-7
            assert abs(a['residual_gap']-b['residual_gap']) < 1e-7


if __name__=='__main__':main()
