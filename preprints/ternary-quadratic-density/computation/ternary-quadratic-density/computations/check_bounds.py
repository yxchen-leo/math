"""Independent finite checks for the valuation bounds. Python 3.10+."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import gcd, isqrt
from pathlib import Path


def val(x):
    def at(a):return (a & -a).bit_length()-1
    return at(x.numerator)-at(x.denominator)


def nonsquare(p):
    return next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)


@lru_cache(None)
def square_mask(a,m):
    return sum(1<<r for r in {a*i*i%m for i in range(m)})


def convolution(x,y,m):
    if x.bit_count()>y.bit_count():x,y=y,x
    z=0
    while x:
        a=x & -x
        z |= y<<(a.bit_length()-1)
        x-=a
    return (z&((1<<m)-1)) | (z>>m)


def enumerate_table(p,coeff,limit):
    """All represented residue classes mod p**(limit+1)."""
    m=p**(limit+1)
    mask=1
    for a in sorted(coeff,key=lambda x:gcd(x,m),reverse=True):
        mask=convolution(mask,square_mask(a,m),m)
    initial=[]
    for parity,u in product((0,1),(1,nonsquare(p))):
        j=next((v for v in range(parity,limit+1,2) if mask>>(u*p**v)&1),None)
        initial.append(j)
    return initial


def local(p,a,b,v,w):
    """Direct formulas for the test families with a=0,1."""
    if a==0:
        if b==0 or pow(-v,(p-1)//2,p)==1:return Q(1),False
        if b%2==0:return Q(p**(b+1)+1,(p+1)*p**b),False
        return Q(2*p**b+1,2*(p+1)*p**(b-1)),True
    # With consecutive reductions the first two unit coefficients alternate.
    assert a==1 and b>=1
    leading=1 if b%2==0 else v
    if pow(-w*leading,(p-1)//2,p)==1:return Q(p**b+1,2*p**b),False
    return Q(1,2)+Q(1,2*(p+1)*p**(b-1)),True


def odd_primes():
    totals=Counter()
    for p,top in [(3,6),(5,4),(7,3),(11,2),(13,2)]:
        j=nonsquare(p)
        for a in (0,1):
            for b in range(a,top+1):
                for v,w in product((1,j),repeat=2):
                    # A rank-two anisotropic block can supply the first odd
                    # layer at b+1 if b is even. Use one extra layer.
                    limit=top+1
                    tab=enumerate_table(p,(1,v*p**a,w*p**b),limit)
                    actual=sum((Q(p,2*(p+1)*p**x)for x in tab if x is not None),Q())
                    formula,aniso=local(p,a,b,v,w)
                    assert tab.count(None)==int(aniso),(p,a,b,v,w,tab,formula)
                    assert actual==formula,(p,a,b,v,w,tab,actual,formula)
                    if aniso:assert val(actual)==-1-val(Q(p+1))
                    if val(actual)>0:
                        assert a==1 and b%2 and p%4==3 and not aniso
                        assert val(actual)==val(Q(p+1))-1
                        assert actual<=Q(p+1,2*p)<=Q(2,3)
                    totals[p]+=1
    return dict(totals)


def first_primes():
    out=[]
    for s in range(1,9):
        d=2**(s+1)
        n=d-1
        while any(n%i==0 for i in range(2,isqrt(n)+1)):n+=d
        out.append((n,str(Q(n+1,2*n))))
    assert out[:4]==[(3,'2/3'),(7,'4/7'),(31,'16/31'),(31,'16/31')]
    return out


def proportions():
    counts=[
        Q(1,6)*Q(1,6), Q(1,6)*Q(1,3), Q(1,12)*Q(3,7), Q(1,12)*Q(15,31),
        Q(1,6)*(Q(5,6)-Q(7,10))*Q(5,6), Q(1,3)*Q(1,4)*Q(2,9),
        Q(1,3)*Q(3,4)*Q(1,6)*Q(4,25)]
    assert counts==[Q(1,36),Q(1,18),Q(1,28),Q(5,124),Q(1,54),Q(1,54),Q(1,150)]
    assert sum(counts)==Q(118981,585900)>Q(1,5)
    return {'entries':list(map(str,counts)),'sum':str(sum(counts))}


def sample(limit):
    """Small height data. This does not supply an asymptotic proof."""
    total=0
    bins=[0]*7
    for b in range(2,limit+1):
        for a in range(1,b):
            if gcd(a,b)!=1:continue
            total+=1
            z=(a & -a).bit_length()-(b & -b).bit_length()
            hits=[z==-1 and 6*a>5*b,z==1 and 3*a>2*b,z==2 and 7*a>4*b,
                  z>=3 and 31*a>16*b,z==-1 and 10*a>7*b and 6*a<=5*b and a%5!=0,
                  z==0 and 9*a>7*b and b%3==0,
                  z==0 and 25*a>21*b and b%3!=0 and b%5==0]
            if any(hits):
                assert sum(hits)==1
                bins[hits.index(True)]+=1
    return {'height':limit,'total':total,'rows':bins,'excluded':sum(bins)}


def main():
    if not __debug__:raise SystemExit('Use Python with assertions enabled')
    p=ArgumentParser()
    p.add_argument('--out',type=Path)
    ns=p.parse_args()
    data=dict(primes=first_primes(),odd_tests=odd_primes(),
              height_bound=proportions(),sample=sample(2500))
    print('PASS',data,flush=True)
    if ns.out:ns.out.write_bytes((json.dumps(data,indent=2)+'\n').encode('ascii'))


if __name__=='__main__':main()
