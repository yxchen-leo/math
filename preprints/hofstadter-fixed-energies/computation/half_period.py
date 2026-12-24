"""Recheck the two endpoints using a shifted, palindromic potential.
Use arcsin at 1/2 to bound pi, a cosine recursion, centre-radius balls,
half-period products and the transpose reflection. Standard library only.
"""
from math import factorial,comb
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError("Assertions required")
bits=217
A=1<<bits

def acos_step(n):
    # arcsin(1/2) = sum binom(2j,j) / (2*16^j*(2j+1)).
    # Consecutive ratios are less than 1/4.
    def term(j):return Q(comb(2*j,j),2*16**j*(2*j+1))
    x=6*sum(term(j) for j in range(127))/n
    y=x+8*term(127)/n
    assert 0<x<y<1
    def trunc(t,k):return sum((-1)**j*t**(2*j)/factorial(2*j) for j in range(k))
    lower=trunc(y,12)
    upper=trunc(x,13)
    v=A*lower//1
    e=-(A*(-upper)//1)-v
    assert 0<=e<=3
    return v,e

def add(u,v):
    return u[0]+v[0],u[1]+v[1]
def invsign(u):return -u[0],u[1]
def mul(u,v):
    x,r=u;y,s=v
    c,d=divmod(x*y,A)
    return c,(abs(x)*s+abs(y)*r+r*s+d+A-1)//A
def double(u):return u[0]*2,u[1]*2
def square(u):return mul(u,u)

def half(n):
    c1=acos_step(n)
    assert n>=4 and n%2==0
    @lru_cache(maxsize=None)
    def cosine(k):
        if k==0:return A,0
        if k==1:return c1
        i,r=divmod(k,2)
        return add(double(mul(cosine(i),cosine(i+r))),invsign(cosine(r)))
    # x=1/(2n) makes the second half of the potential the reverse
    # of the first. Compose already-built subproducts in groups of three.
    def after(M,N):
        return [[add(mul(M[i][0],N[0][j]),mul(M[i][1],N[1][j]))
                 for j in range(2)] for i in range(2)]
    def block(i,j):
        if i+1==j:
            u=invsign(double(add(cosine(0),cosine(2*i+1))))
            return [[u,(-A,0)],[(A,0),(0,0)]]
        if i+2==j:return after(block(i+1,j),block(i,i+1))
        l=(j-i)//3
        return after(block(i+2*l,j),after(block(i+l,i+2*l),block(i,i+l)))
    (a,b),(c,d)=block(0,n//2)
    # Trace of J M^T J M equals a^2+d^2-b^2-c^2, J=diag(1,-1).
    m,r=add(add(square(a),square(d)),invsign(add(square(b),square(c))))
    m-=2*A
    lower=abs(m)-r
    upper=abs(m)+r
    assert lower>4*A
    return dict(denominator=n,sign=1 if m>0 else -1,lower_power_of_two=lower.bit_length()-1-bits,
                upper_power_of_two=upper.bit_length()-bits,relative_error_bits=lower.bit_length()-(2*r).bit_length()-1)

if __name__=="__main__":
    refs=json.loads((Path(__file__).parent/'data'/'narrow_interval.json').read_bytes())
    a,b=half(100002),half(100000)
    for r,v in [(a,refs['left']),(b,refs['right'])]:
        for k in ('denominator','sign','lower_power_of_two','upper_power_of_two'):
            assert r[k]==v[k]
    assert a['sign']==-1 and b['sign']==1
    print(json.dumps(dict(bits=bits,left=a,right=b),indent=2))
