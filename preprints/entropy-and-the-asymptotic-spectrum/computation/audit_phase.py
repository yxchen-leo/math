"""Plot data for the lattice terms of Theorems 18 and 19.

This script uses ordinary double precision. The universal nonconvergence
claim follows from the proof, not sample values of the phase.
"""
from math import erfc, sqrt, log, log2, exp, pi, fsum
from pathlib import Path
from statistics import NormalDist
import json, sys

root = Path(__file__).resolve().parent
def F(m,k):
    return (2.**(1+m)*(1-2.**(-k))*225.)**(1/3)
c=F(-3,8)/4
e=(F(-3,7)+F(-2,9))/8
alpha=2*(e-c)
beta=2*(F(-2,8)/4-e)
shift=3*log2(beta/alpha)
u=2/9

def outside(t,m,sd):
    a=sd*sqrt(2)
    return .5*(erfc((t-m)/a)+erfc((t+m)/a))

def moment(t,q,plus,both=True):
    # t is the vertex height of the quadratic before rounding.
    # The functions are shifted by an integer to make t <= 1.
    from math import ceil
    j=ceil(t)-1
    t-=j
    a=sqrt(5)*q
    loc=a/2 if plus else 4*a/9
    b=2*a/5-loc
    d=a/3-loc
    sig=1/sqrt(3 if plus else 2)
    D=2 if plus else 3
    p=[]
    w=[]
    for k in range(0,-181,-1):
        if plus:
            cuts=[(k,1,(sqrt(2)-1)*2.**((k+1)/2))]
        else:
            cuts=[(k+shift,2,beta/2*2.**(k/3)),(k,2,alpha/2*2.**(k/3))]
        for r,h,amt in cuts:
            threshold=sqrt(max(0.,(t-r)*log(2)/(2 if plus else 4.5)))
            z=outside(threshold,b,1/sqrt(5))
            p.append(z/h)
            if both:
                tail=outside(threshold,d,sig)
                w.append(amt*tail)
        if z<1e-18 and (not both or tail*amt<1e-18):break
    mu=j+1-fsum(p)
    if not both:return mu
    if plus:
        W=(2-fsum(w))*(2*pi*u)**(-.25)/sqrt(3)*exp(-a*a/12)
    else:
        W=(c*2.**(1/3)-fsum(w))/sqrt(2)*exp(-a*a/18)
    return mu,j+D*log2(W)

def evaluate(q,plus,theta):
    mu=theta-.5-(1-q*q)/10
    x0=moment(0,q,plus,False)
    left=mu-x0
    lo,hi=left-1.01,left+1.01
    for j in range(50):
        mid=(lo+hi)*.5
        if moment(mid,q,plus,False)<mu:lo=mid
        else:hi=mid
    prob,cost=moment((lo+hi)*.5,q,plus)
    assert abs(prob-mu)<2e-6
    return cost-theta

def main():
    if not __debug__:raise ValueError('assertions must be enabled')
    exact=json.loads((root/'data'/'coin.json').read_bytes())['intervals']
    for plus in (True,False):
        v=evaluate(0,plus,0)
        lo,hi=map(float,exact['plus' if plus else 'minus']['constant'])
        assert lo<v<hi
        for q in (-1.3,0,.4,1,2):
            for t in (-2.7,-1.2,0,.2,.8,2.3):
                a,b=moment(t,q,plus)
                d,m=moment(t+1,q,plus)
                assert abs(a+1-d)+abs(b+1-m)<1e-11
                assert abs(evaluate(q,plus,t)-evaluate(-q,plus,t))<1e-10
    q=1
    out=[]
    for j in range(201):
        x=j/200
        a,b=evaluate(q,True,x),evaluate(q,False,x)
        out.append([x,round(a,9),round(b,9),round(b-a,9)])
    assert out[0][1:]==out[-1][1:]
    knots=[(moment(t,q,plus,False)+.5+(1-q*q)/10)%1
           for plus,t in [(True,0),(False,0),(False,shift)]]
    low=min(out,key=lambda a:a[-1])
    high=max(out,key=lambda a:a[-1])
    result=dict(quantile=q,error_rate=round(1-NormalDist().cdf(q),12),
                turns=[round(v,10) for v in knots],sample_min=low,sample_max=high,
                headings=['phase','same','opposite','difference'],samples=out)
    dest=root/'data'/'phase.json'
    if '--write' in sys.argv:dest.write_text(json.dumps(result)+'\n',encoding='utf8',newline='\n')
    else:
        old=json.loads(dest.read_bytes())
        for a,b in zip(out,old['samples'],strict=True):
            assert max(abs(x-y) for x,y in zip(a,b))<1e-7
        for a,b in zip(result['turns'],old['turns'],strict=True):assert abs(a-b)<1e-7
        assert all(result[k]==old[k] for k in ('quantile','error_rate','headings'))
        assert all(max(abs(x-y) for x,y in zip(result[k],old[k]))<1e-7 for k in ('sample_min','sample_max'))
    print('OK',low,high,result['turns'])


if __name__=='__main__':main()
