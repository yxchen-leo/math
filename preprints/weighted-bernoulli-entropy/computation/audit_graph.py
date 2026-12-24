"""Eight-bit W1,+ path. All probabilities exact, all logarithms enclosed."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import json, sys


def short_ln(z, n=16):
    assert Q(1)<=z<=Q(2)
    v=(z-1)/(z+1)
    s=2*sum(v**j/j for j in range(1,2*n,2))
    return s,s+2*v**(2*n+1)/((2*n+1)*(1-v*v))


@lru_cache(None)
def log_interval(x):
    x=Q(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x< Q(2)**k:k-=1
    a,b=short_ln(x/Q(2)**k)
    c,d=short_ln(Q(2))
    return a+min(k*c,k*d),b+max(k*c,k*d)


def log_sum(c,weights):
    l=h=Q(c)
    for x,w in weights.items():
        if not w:continue
        a,b=log_interval(x)
        l+=min(a*w,b*w)
        h+=max(a*w,b*w)
    return l,h


def graph():
    P,E=Counter(),Counter()
    eta=Q(1,10**6)
    for r in permutations(range(8)):
        # The first 4 coordinates form one of the two specified groups.
        mix=1
        if set(r[:4]) in ({0,1,2,3},{4,5,6,7}):
            mix+=(10**6-1)*(factorial(8)//(2*factorial(4)**2))
        v=0
        P[v]+=mix
        for i in r:
            next_v=v+(1<<i)
            E[v,next_v]+=mix
            v=next_v
            P[v]+=mix
    for weights in (P,E):
        for x in weights:weights[x]=Q(weights[x],10**6*factorial(8))
    assert len(P)==256 and len(E)==1024 and min(E.values())>0
    count=[1,8,12,8,2,8,12,8,1]
    for k in range(9):
        layer={x:y for x,y in P.items() if x.bit_count()==k}
        assert sum(layer.values())==1
        for i in range(8):
            assert sum(y for x,y in layer.items() if (x>>i)&1)==Q(k,8)
        b=eta/comb(8,k)
        assert Counter(layer.values())==Counter({b+(1-eta)/count[k]:count[k],
                                                b:comb(8,k)-count[k]})
    outgoing,incoming=Counter(),Counter()
    out2,in2=Counter(),Counter()
    h={}
    t=Q(1,2)
    def B(m,k):return comb(m,k)*t**k*(1-t)**(m-k)
    for (x,z),u in E.items():
        k=x.bit_count()
        outgoing[x]+=u
        incoming[z]+=u
        for i in range(8):
            if (z>>i)&1: continue
            y=z|(1<<i)
            L=u*E[z,y]/P[z]
            assert 56*B(6,k)*L*B(8,k+1)*P[z]==64*B(7,k)*B(7,k+1)*u*E[z,y]
            out2[x,z]+=L
            in2[z,y]+=L
            h[x,z,y]=L
    assert len(h)==8*7*64
    assert all((x==0 or incoming[x]==u) and (x==255 or outgoing[x]==u)
               for x,u in P.items())
    assert all((x==0 or in2[x,z]==u) and (z==255 or out2[x,z]==u)
               for (x,z),u in E.items())
    assert h[7,15,31]==((1-eta)/8+eta/280)**2/((1-eta)/2+eta/70)
    assert h[7,23,31]==eta/1120<h[7,15,31]
    # Direct H'' = -sum f'^2/f -sum f'' log f using the 256 endpoint masses.
    J=0
    C=Counter()
    for x,u in P.items():
        k=x.bit_count()
        f=B(8,k)*u
        r=4*(k-4)
        J+=r**2*f
        C[f]-=f*(r*r-32)
    assert J==32 and sum(C.values())==0
    a,b=log_sum(-J,C)
    assert Q(679938748,10**8)<a<=b<Q(679938750,10**8)
    c,d=log_sum(-32,{3:7,35:Q(35,4)})
    assert Q(67995,10000)<c<=d<Q(67996,10000)
    bound=224*eta*(8*log_interval(2)[1]+1+log_interval(1/eta)[1])
    assert bound<Q(46,10000) and c-bound>Q(679,100)
    return dict(vertices=len(P),edges=len(E),two_steps=len(h),eta=str(eta),
                unperturbed_interval=['6.7995','6.7996'],
                perturbed_interval=['6.79938748','6.79938750'],
                first_order=str(h[7,15,31]),swapped=str(h[7,23,31]))


def projected():
    E,P,L=Counter(),Counter(),Counter()
    for r in permutations((1,2,3,4)):
        x=r[0]
        z=x+r[1]
        y=z+r[2]
        E[1,x,z]+=Q(1,24)
        E[2,z,y]+=Q(1,24)
        P[z]+=Q(1,24)
        L[x,z,y]+=Q(1,24)
    assert P[5]==Q(1,3) and P[2]==0
    assert L[1,5,6]==0 and E[1,1,5]*E[2,5,6]/P[5]==Q(1,48)
    return dict(weights=[1,2,3,4],middle=5,true_triple='0',product='1/48')


if __name__=='__main__':
    out=dict(cube=graph(),projection=projected())
    f=Path(__file__).resolve().parent/'data'/'audit_graph.json'
    if '--write' in sys.argv:
        f.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        assert out==json.loads(f.read_bytes())
    print('OK',out['cube']['perturbed_interval'])
