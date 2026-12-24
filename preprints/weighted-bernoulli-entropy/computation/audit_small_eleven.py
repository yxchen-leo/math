"""Verify the finite rational tables for m=2,...,23. No optimizer required."""
from math import comb
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from audit_eleven import LOG,UNIT
from audit_kernel import loglo
from audit_sharp import split
import json

FILE=Path(__file__).with_name("data")/"eleven-small-rows.json"
SCALE=10**6
R=11


def restrict(row,bits):
    for b in bits:
        row=split(row)[int(b)]
    return row


def laws(m,bits):
    # Column j contains the Bernstein controls of the m+1 masses and the
    # m+1 masses times t. Everything is scaled by m * 2^(m*len(bits)).
    mass=[]
    cost=[]
    for k in range(m+1):
        a=[0]*(m+1)
        a[k]=m
        b=[0]*(m+1)
        b[k]=2*k*(m-k)
        if k>0:b[k-1]=-(k-1)*(m-k+1)
        if k<m:b[k+1]=-(k+1)*(m-k-1)
        mass.append(restrict(a,bits))
        cost.append(restrict(b,bits))
    scale=m<<(m*len(bits))
    return list(zip(*mass)),list(zip(*cost)),scale


def verify(m,bits,f,c):
    assert len(f)==m+1 and c>=0 and all(type(x) is int for x in [*f,c])
    for d in range(2,m+1,2):
        v=restrict(f[d//2:m-d//2+1],bits)
        assert m*max(v)<=d*c<<((m-d)*len(bits))
    x,z,scale=laws(m,bits)
    caps=[min(R,comb(m,k)) for k in range(m+1)]
    h=0
    assert SCALE==UNIT
    L=27720 # divisible by 1,...,11
    for row,col in zip(x,z):
        assert min(row)>=0 and sum(row)==scale and sum(col)==0
        w=0
        for k,(u,v) in enumerate(zip(row,col)):
            w+=max(L*((LOG[r]+int(r>1 and v>0))*v-(r-1)*f[k]*u)
                   +c*(2*(r*r//4))*(L//r)*u for r in range(1,caps[k]+1))
        h=max(h,w)
    return Q(h,scale*UNIT*L)


def run():
    for r in range(2,R+1):
        assert Q(LOG[r],UNIT)<loglo(Q(r))<=-loglo(Q(1,r))<Q(LOG[r]+1,UNIT)
    data=json.loads(FILE.read_text(encoding='utf8'))
    result=[]
    for m in range(2,24):
        last=0
        worst=0
        depth=0
        vals=data[str(m)]
        for bits,c,f in vals:
            assert bits and set(bits)<={'0','1'}
            left=Q(int(bits,2),1<<len(bits))
            assert last==left
            last=left+Q(1,1<<len(bits))
            a=verify(m,bits,f,c)
            assert a<Q(999,1000)
            worst=max(a,worst)
            depth=max(depth,len(bits))
        assert last==Q(1,2)
        result.append(dict(m=m,intervals=len(vals),depth=depth,
                      millionths=-((-worst*UNIT).__floor__())))
    return result


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not disable assertions.")
    print(json.dumps(run(),indent=2))
