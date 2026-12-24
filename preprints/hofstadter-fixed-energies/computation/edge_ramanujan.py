"""Independent endpoint test. Use Dirichlet determinants at x=1/2
and sums of squares over primitive roots, with Ramanujan sums.
No calls to edge_audit. Argument E is always an integer.
"""
from functools import lru_cache
from math import gcd
import json
if not __debug__:raise RuntimeError('Enable assertions')

@lru_cache(None)
def ram(n):
    # Sum of the k-th powers of primitive n-th roots. Remove all
    # proper orders from the sum over all n-th roots.
    divisors=[a for a in range(1,n) if n%a==0]
    v=tuple((n if k==0 else 0)-sum(ram(a)[k%a] for a in divisors) for k in range(n))
    assert v[0]==sum(gcd(x,n)==1 for x in range(1,n+1))
    return v

def determinant(n,E,i,j):
    # Determinant for sites [i,j), as a vector in Z[z]/(z^n-1).
    prev=[0]*n
    t=[1]+[0]*(n-1)
    for k in reversed(range(i,j)):
        a=t[k:]+t[:k]
        b=t[-k:]+t[:-k]
        prev,t=t,[E*x+y+z-v for x,y,z,v in zip(t,a,b,prev)]
    return t

def answer(n,E):
    v=determinant(n,E,0,n)
    if n>1:
        cut=determinant(n,E,1,n-1)
        v=[a-b for a,b in zip(v,cut)]
    v[0]+=2*(-1)**n
    assert v[1:]==v[:0:-1]
    c=ram(n)
    mean=sum(t*u for t,u in zip(v,c))
    s2=sum(t*sum(x*y for x,y in zip(v,c[-j:]+c[:-j])) for j,t in enumerate(v))
    assert s2*c[0]>=mean*mean
    matches=[]
    for value in (-4,4):
        d=s2-2*value*mean+16*c[0]
        assert d>=0
        if not d:matches.append(value)
    assert len(matches)<=1
    return matches[0] if matches else None

def main():
    hits={}
    cnt=0
    for E in (-4,-3,-2,-1,1,2,3,4):
        r=[]
        for n in range(1,(201,263,50,6)[abs(E)-1]+1):
            y=answer(n,E)
            if y is not None:r.append([n,y])
            cnt+=1
        hits[str(E)]=r
    assert cnt==1040
    assert hits=={'-4':[[1,-4]],'-3':[],'-2':[[3,4],[8,4]],'-1':[],
                  '1':[],'2':[[3,-4],[8,4]],'3':[],'4':[[1,4]]}
    for n in range(1,101):
        assert answer(n,0)==(None if n%2 else 4*(-1)**(n//2))
    return dict(nonzero_cases=cnt,zero_checks=100,edge_denominator_and_value=hits)
if __name__=='__main__':print(json.dumps(main(),indent=2))
