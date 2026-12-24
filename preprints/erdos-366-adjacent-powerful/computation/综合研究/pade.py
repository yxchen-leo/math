"""A family of two-slot Witt forms. Exact F_p tests, not a proof for all p.
The surrounding proof is in 两坐标探测.md. No third-party dependencies.
"""
from math import isqrt,comb
import sys,json


def prime(p):
    return p>1 and all(p%i for i in range(2,isqrt(p)+1))


def conv(x,y,p):
    z=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j]+=a*b
    return [a%p for a in z]


def evaluate(P,x,p):
    s=0
    for y in reversed(P):s=(s*x+y)%p
    return s


def build(p):
    assert prime(p) and p>=17
    l=(p-3)//12
    u=(p-1)//2
    v=p+2*l-u
    assert 1<=l and 2*l<=u and 2*u<=p and 3*v<=2*p
    # Independent construction of the Witt carry using binomial coefficients.
    D=[0]
    c=1
    for j in range(1,p):
        c=c*(p+1-j)//j
        assert c%p==0
        D.append(((-1)**(j-1)*(c//p))%p)
        assert j*D[-1]%p==1
    pairs=[]
    for s in (l-1,l):
        h=[(-1)**i*comb(s,i)*comb(u-i-1,s)%p for i in range(s+1)]
        full=conv(h,D,p)
        J=[0]*p
        for i,a in enumerate(full):J[(i-u)%p]+=a
        J=[a%p for a in J]
        assert not any(J[p-l+1:])
        assert h[-1] and (bool(J[p-l])==(s==l-1))
        J=J[:p-l+1]
        # Check exact divisibility by t^p-1 without using the sum formula.
        shifted=[0]*u+J
        poly=[0]*p+full
        for i,j in enumerate(shifted):poly[i]-=j
        for i in range(len(poly)-1,p-1,-1):
            poly[i-p]+=poly[i]
        assert all(x%p==0 for x in poly[:p])
        pairs.append((h,J))
    (a,b),(c,d)=pairs
    det=conv(c,b,p)
    for i,v0 in enumerate(conv(a,d,p)):det[i]=(det[i]-v0)%p
    assert len(det)==p+1 and not any(det[1:p]) and det[p] and (det[p]+det[0])%p==0
    return u,v,l,pairs


def check(p):
    u,v,l,pairs=build(p)
    if p<120:
        # By homogeneity y=1 suffices for the base point. W is arbitrary.
        for t in range(2,p):
            for W in range(p):
                assert any((evaluate(h,t,p)*W+pow(t,u,p)*evaluate(J,t,p))%p
                           for h,J in pairs)
    if p>=1000:
        d=2*p+l
        assert 1000*u>=239*d and 1000*v>=318*d and 1000*p>=480*d
    return (p,u,v,l)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    bound=int(sys.argv[1]) if sys.argv[1:] else 1100
    tests=[check(p) for p in range(17,bound+1) if prime(p)]
    print(json.dumps(dict(tests=len(tests),first=tests[:3],last=tests[-3:])))
