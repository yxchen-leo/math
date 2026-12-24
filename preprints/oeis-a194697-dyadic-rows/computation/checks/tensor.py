"""Absorbing Pascal walks, integral wire dimensions and homogeneous addresses.

Pure Python 3.10+. Examples: python -B tensor.py --save
The direct walk does not call the submask formula or the binary automata.
All determinants and ranks checked here use integers, with no roundoff.
"""
from __future__ import annotations

import argparse
from functools import cache

import json

from pathlib import Path


def walk(d: int, N: int):
    support={d}
    for _ in range(N):
        yield len(support)
        support={x+1 for x in support}^{x-1 for x in support if x>1}


def submasks(n: int):
    m=n
    while True:
        yield m
        if m==0:
            return
        m=(m-1)&n


def by_intersection(d: int, n: int):
    return sum(1 for m in submasks(n) if m<d or ((m-d)&n)!=(m-d))


def w(n: int):
    return 1 << n.bit_count()


@cache
def g(d: int, n: int):
    if d==0:
        return 0
    if n<d:
        return w(n)
    if not d&1:
        return (1+(n&1))*g(d//2,n//2)
    if n&1:
        return g(d//2,n//2)+g(d//2+1,n//2)
    return w(n//2)


def homogeneous3(n: int):
    a,b,c,e=1,1,1,1
    for bit in format(n,"b"):
        if bit=="0":
            a,b,c,e=a,a,b,a
        else:
            a,b,c,e=2*a,b,2*b,b+c
    return a,b,c,e


def train3(n: int, length: int):
    if length==0:
        return 1
    digits=format(n,"0"+str(length)+"b")
    assert len(digits)==length
    a,b=1,1
    for bit in digits[:-2]:
        a,b=(a,a) if bit=="0" else (2*a,b)
    if length==1:
        a,b=1,2
    else:
        a,b=(a,a+b) if digits[-2]=="0" else (2*a,3*b)
    return (a,b)[int(digits[-1])]


def powerlog(d: int):
    assert d>0
    return (d&-d).bit_length()-1


def hankel(d: int):
    nu=powerlog(d)
    D=d>>nu
    small=set()
    s=2
    while (D>>(s-1))>0:
        small.update([x for x in [D>>s,(D>>s)+1] if x>0])
        s+=1
    small.add(1)
    return nu+2 if D==1 else nu+3+len(small)


def cut(d: int, p: int, s: int):
    nu=powerlog(d)
    if s<=nu:
        return 1
    a=d>>s
    if s==nu+1:
        return int(max(a,1)<1<<p)+1
    return 1+sum(0<x<(1<<p) for x in (a,a+1))


def bareiss(matrix):
    """Fraction-free determinant with row pivoting."""
    mat=[list(row) for row in matrix]
    prev=sign=1
    for i in range(len(mat)-1):
        if not mat[i][i]:
            k=next((k for k in range(i+1,len(mat)) if mat[k][i]),None)
            if k is None:
                return 0
            mat[i],mat[k]=mat[k],mat[i]
            sign=-sign
        pivot=mat[i][i]
        for row in mat[i+1:]:
            for j in range(i+1,len(row)):
                v=pivot*row[j]-mat[i][j]*row[i]
                row[j],r=divmod(v,prev)
                assert not r
        prev=pivot
    return sign*mat[-1][-1]


def primitive(matrix, dim):
    """Take unimodular column/row operations until only a zero matrix remains.

    Unit pivots suffice for the matrices tested. A remaining nonzero block
    detects unexpected rank. This routine is not a general Smith algorithm.
    """
    a=[list(v) for v in matrix]
    assert all(len(r)==len(a[0]) for r in a)
    for k in range(dim):
        unit=next(((i,j) for i in range(k,len(a)) for j in range(k,len(a[0]))
                   if abs(a[i][j])==1),None)
        if unit is None:
            return False
        i,j=unit
        a[k],a[i]=a[i],a[k]
        for row in a:
            row[j],row[k]=row[k],row[j]
        u=a[k][k]
        for row in a[k+1:]:
            v=row[k]*u
            for j in range(k,len(row)):
                row[j]-=v*a[k][j]
        # The remaining entries in pivot row can be cleared by subtracting
        # integer multiples of pivot column, which does not affect this block.
    return all(not any(r[dim:]) for r in a[dim:])


def trial(max_d, length):
    N=1<<length
    finite=large=0
    many=0
    examples=[]
    for d in range(1,max_d+1):
        seq=list(walk(d,N))
        for n,e in enumerate(seq):
            assert e==by_intersection(d,n)==g(d,n), (n,d)
            many+=1
        for L in range(1,length+1):
            for s in range(L+1):
                p=L-s
                A=[seq[r<<s:(r+1)<<s] for r in range(1<<p)]
                r=cut(d,p,s)
                assert primitive(A,r), (d,p,s,r)
                finite+=1
        # Leading zeros are allowed. Select all short address words and
        # all prefixes 0..d and verify that the predicted rank is attained.
        q=d.bit_length()+1
        a=[[g(d,(n<<s)+j) for s in range(q+1) for j in range(1<<s)]
           for n in range(d+1)]
        r=hankel(d)
        assert primitive(a,r), (d,r)
        large+=1
        if d<=16:
            examples.append(dict(d=d,hankel=r,cuts=[cut(d,length-s,s) for s in range(length+1)]))
    for L in range(length+1):
        for n in range(1<<L):
            a,b,c,e=homogeneous3(n)
            assert (a,b,c,e)==(w(n),g(1,n),g(2,n),g(3,n))
            assert train3(n,L)==e
    m=[[g(3,(n<<s)+j) for s,j in [(0,0),(1,0),(1,1),(2,1)]] for n in range(4)]
    det=bareiss(m)
    assert abs(det)==1
    for i in range(1,2049):
        h=1<<i
        n=h//3
        e=homogeneous3(n)[-1]
        expect=(1<<(i//2)) if i%2 else (2 if i==2 else 3<<(i//2-2))
        assert e==expect
    return dict(max_distance=max_d,max_length=length,absorbing_walk_terms=many,
                finite_smith_checks=finite,hankel_blocks=large,
                homogeneous3_minor=m,determinant=det,dyadic_exponents=2048,
                examples=examples)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",action="store_true")
    parser.add_argument("--length",type=int,default=10)
    parser.add_argument("--distance",type=int,default=64)
    options=parser.parse_args()
    if options.length<2 or options.distance<1 or not __debug__:
        raise ValueError("need length >= 2, distance >= 1, and assertions enabled")
    result=trial(options.distance,options.length)
    print({k:v for k,v in result.items() if k!="examples"})
    if options.save:
        Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
