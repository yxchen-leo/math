"""Exact demonstrations for the geometric information-set bound. No floating point.
Run with Python 3.10+. No packages are needed; output is deterministic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, gcd, isqrt, factorial
from pathlib import Path
import json

def dot(p,q):return sum(x*y for x,y in zip(p,q,strict=True))
def det_orientation(p,q):return p[0]*q[1]-p[1]*q[0]
def project(terms,S):return {tuple(w[i] for i in S) for w,a in terms.items() if a}
def rank(terms,S,p=0):
    n=len(next(iter(terms)))
    R=sorted(project(terms,S))
    T=sorted(set(range(n))-set(S))
    C=sorted(project(terms,T))
    M=[[F(0) for _ in C] for _ in R]
    for w,a in terms.items():
        if a:
            M[R.index(tuple(w[i] for i in S))][C.index(tuple(w[i] for i in T))]=int(a)%p if p else F(a)
    k=0
    for col in range(len(C)):
        pivot=next((i for i in range(k,len(R)) if M[i][col]),None)
        if pivot is None: continue
        M[k],M[pivot]=M[pivot],M[k]
        a=M[k][col]
        y=pow(a,-1,p) if p else 1/a
        for i in range(k+1,len(R)):
            z=M[i][col]*y
            if z:
                M[i]=[(u-z*v)%p if p else u-z*v for u,v in zip(M[i],M[k],strict=True)]
        k+=1
    return k

def crossing():
    T={(i,j,i,(j+int(i==2))%3):1 for i,j in product(range(3),repeat=2)}
    ranks={}
    for k in (1,2):
        for S in combinations(range(4),k):
            r=rank(T,S)
            for p in (2,3,5,7):
                assert rank(T,S,p)==r
            ranks[''.join('ABCD'[i] for i in S)]=r
    assert ranks==dict(A=3,B=3,C=3,D=3,AB=9,AC=2,AD=9,BC=9,BD=2,CD=9)
    bases=[S for S in combinations(range(4),2) if len(project(T,S))==9]
    assert bases==[(0,1),(0,3),(1,2),(2,3)]
    # Direct product of weights for the horizontal input/output partition
    U={w:(2**(w[0]==2)*3**(2*(w[1]==0))) for w in T}
    assert gcd(*U.values())==1
    assert prod(U.values())==2**3*3**6
    for S in bases:
        assert rank(U,S,2)==6 and rank(U,S,3)==6 and rank(U,S,5)==9
    assert sum(a*a for a in U.values())==498
    return dict(ranks=ranks,bases=bases,squared_norm=498,
                valuations={'2':3,'3':6},ranks_mod_2_and_3=[6,6])

def three_crossings():
    # Wires y=0, y=x+1 and y=1-x/2 from x=-4 to 4. The pairwise
    # intersection abscissas -1,0,2 are distinct. Alphabets 2,3,5.
    endpoints=[(-4,0),(-4,-3),(-4,3),(4,0),(4,5),(4,-1)]
    nodes=[(-1,0),(0,1),(2,0)]
    q=(2,3,5)
    T={}
    for a,b,c in product(*map(range,q)):
        b1=(b+a)%3
        c1=(c+b1)%5
        a1=(a+int(c1 in (0,3)))%2
        T[(a,b,c,a1,b1,c1)]=(1+a+b)*(1+b1+c)*(1+a+c1)
    assert len(T)==30
    # Each edge is (one endpoint, other endpoint, alphabet).
    E=[]
    for i in range(3):
        line=[endpoints[i]]+[[nodes[0],nodes[2]],[nodes[0],nodes[1]],[nodes[1],nodes[2]]][i]+[endpoints[i+3]]
        E += [(x,y,q[i]) for x,y in zip(line,line[1:])]
    # Pairwise differences of positions define the wall normals in direction space.
    # Every ray has integer coordinates bounded by 8. Sums of adjacent representatives
    # lie in [-16,16]^2. It suffices to test every integer direction in that box.
    orientations=set()
    cuts={}
    for g in product(range(-16,17),repeat=2):
        heights={v:dot(g,v) for v in endpoints+nodes}
        h=sorted(heights.values())
        if len(set(h))<len(h):continue
        high=tuple(i if heights[endpoints[i]]>heights[endpoints[i+3]] else i+3 for i in range(3))
        assert len(project(T,high))==30
        orientations.add(high)
        for t in h[:-1]:
            S=tuple(i for i,z in enumerate(endpoints) if heights[z]>t)
            cap=prod(k for x,y,k in E if (heights[x]>t)!=(heights[y]>t))
            assert cuts.setdefault(S,cap)==cap
    assert len(orientations)==6
    for S,c in cuts.items():assert rank(T,S)==c
    assert len(cuts)>0
    return dict(words=len(T),leading_sets=sorted(orientations),cuts=len(cuts),
                cut_ranks=sorted(Counter(cuts.values()).items()))

def invariant_six():
    # A six-copy determinant test, with the FIRST coordinate represented by bit 0.
    matchings=[[(5,i)]+[((i+j)%5,(i-j)%5) for j in (1,2)] for i in range(4)]
    terms=Counter()
    for w in product((1,2,4,8,15),repeat=6):
        sign=prod(((w[y]>>i)&1)-((w[x]>>i)&1) for i,pairs in enumerate(matchings) for x,y in pairs)
        if sign:terms[(tuple(sorted(w)),sign)]+=1
    assert terms=={((1,2,4,8,15,15),1):6}
    return dict(matchings=matchings,positive=6,negative=0,monomial=[1,2,4,8,15,15])

if __name__=='__main__':
    result=dict(crossing=crossing(),network=three_crossings(),degree6=invariant_six())
    raw=json.dumps(result,ensure_ascii=False,indent=2)+'\n'
    f=Path(__file__).with_name('network_proof_data.json')
    if f.exists():assert f.read_text(encoding='utf8')==raw
    else:f.write_text(raw,encoding='utf8')
    print(result)
