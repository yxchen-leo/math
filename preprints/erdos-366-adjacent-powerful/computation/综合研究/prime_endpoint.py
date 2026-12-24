"""Exclude prime-power endpoints, at any height, for a finite list of parameters.
Standard library + class_number.py. Completeness of the list is NOT assumed here.
"""
from math import isqrt, prod
from class_number import tests, class_number

# d, test divisor for j=1 (-1 parity, 0 special), test divisor for j=2
# (0 class-number method), nonsquare modulus for j=4
TABLE = [
    (46,3,5,7), (430,2,7,7), (1817,7841,3,3), (58254,1553,5,31),
    (209991,2,5,11), (1752299,5,7,7), (3124318,53,47,5),
    (4099215,-1,701,11), (5374184665,157,73,11), (6459560882,0,3,3),
    (16466394154,3,5,11), (17451248829,2,5,37), (20565608894,3,5,7),
    (25666082990,553093,3,3), (117477414815,79,3,3), (125854178626,83,5,13),
    (1004569189366,3,0,13), (1188580642033,3,617,5),
    (15826129757609,3,5,17), (18803675974841,599,0,11),
    (20256129307923,-1,2,5), (39028039587479,-1,5,3), (331914313984493,2441,17,3)
]
# d -> (prime exponent : (valuation in class number, finite-field modulus))
SPECIAL = {
    1004569189366: {2:(1,3),3:(1,13),19:(1,191),37:(1,149),103:(1,619)},
    18803675974841: {2:(5,11),7:(2,29),13:(1,53),227:(1,5449)}
}


def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))


def pell(d,mod):
    """Return CF period and x, y modulo mod of the least norm-one unit."""
    s=isqrt(d)
    assert 1<s*s<d and d%4 and all(d%(t*t) for t in range(3,s+1,2))
    x0,x=0,1
    y0,y=1,0
    p,q=0,1
    k=0
    while True:
        a=(s+p)//q
        x0,x=x,(a*x+x0)%mod
        y0,y=y,(a*y+y0)%mod
        p=a*q-p
        q=(d-p*p)//q
        k+=1
        if q==1:break
    assert p==s and (x*x-d*y*y-(-1)**k)%mod==0
    if k%2:
        x,y=(2*x*x+1)%mod,(2*x*y)%mod
    assert (x*x-d*y*y-1)%mod==0
    return k,x,y


def test(row):
    d,p,q,z=row
    spec=SPECIAL.get(d,{})
    mod=2*d*max(1,p)**3*max(1,q)**2*z*prod(a for v,a in spec.values())
    if p==0:mod*=2*631**4*619*8269
    k,x,y=pell(d,mod)
    assert y%d==0
    out=dict(d=d,period=k,modulus=mod,x_res=x,y_res=y)
    if p<0:
        assert x%2==0
        out['j1']='even trace coordinate'
    elif p>0:
        assert x%2 and prime(p)
        m=(x+1)//2
        assert m%p==0 and m%p**3
        out['j1']=[p,m%p**3]
    else:
        assert d==6459560882 and x%2
        assert all(prime(t) for t in (631,619,8269))
        assert (x+1)//2%(619*8269)==0
        n=(x-1)//2
        assert n%631**3==0 and n%631**4 and n>631**3
        out['j1']=[631,n%631**4,619,8269]
    if q:
        assert prime(q) and x%q==0 and x%(q*q)
        out['j2']=[q,x%(q*q)]
    else:
        assert x%2 and spec
        h=class_number(d)
        assert prod(r**e for r,(e,a) in spec.items())==h['h']
        cert=[]
        for r,(e,a) in spec.items():
            assert e>0 and prime(r) and prime(a) and (a-1)%r==0
            rem=pow(x,(a-1)//r,a)
            assert rem not in (0,1)
            cert.append([r,e,a,x%a,rem])
        out['j2']=dict(forms=h,tests=cert)
    assert prime(z) and z>2 and pow(2*x*x-1,(z-1)//2,z)==z-1
    out['j4']=[z,(2*x*x-1)%z]
    return out


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    import json
    tests()
    assert len(set(d for d,*_ in TABLE))==len(TABLE)==23
    for row in TABLE:print(json.dumps(test(row),separators=(',',':')),flush=True)
