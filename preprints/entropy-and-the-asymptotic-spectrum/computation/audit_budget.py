"""Exact upper and lower bounds obtained without the interpolation inequality.
Python 3.10+, no external dependencies. Run python -B audit_budget.py.
"""
from math import comb, isqrt
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent

def bound(n,J,D):
    # In units 10^-n, per-point masses are integers.  For every group size
    # the charge for k points is rounded DOWN, so this is an upper bound.
    # A group with size 2^j may be used at most comb(n,j) times.
    cap=isqrt((1<<J)*D*D)
    sc=[0]*(cap+1)
    for j in range(n+1):
        value=4**(n-j)*3**j
        options=[(isqrt(k*D*D),k*value) for k in range(1,min(2**j,2**J)+1)]
        for _ in range(min(comb(n,j),cap//D)):
            # prev[b] is the best score with budget AT MOST b.  Only one
            # option for this particular group is allowed.
            prev=sc
            sc=prev.copy()
            for w,s in options:
                for b in range(cap,w-1,-1):
                    if (v:=prev[b-w]+s)>sc[b]: sc[b]=v
    return sc[-1]

def exact(n,J):
    # The lower bound uses an actual coarse word with J occurrences of
    # the second letter. No rounding in its exact cost sqrt(2^J).
    need=4**(n-J)*3**J*(1<<J)
    for d in [1,2,4,8,16,32,64,128,256]:
        v=bound(n,J,d)
        assert v>=need
        if v==need:
            return dict(n=n,J=J,denominator=d,verified_max_mass=str(F(v,10**n)))
    raise ArithmeticError((n,J,v,need))

def compare_root_sum(ks,budget_sq):
    # Exact comparison of sum of nonnegative square roots with sqrt(B).
    # Equality is immediate if each root is a rational multiple of sqrt(B).
    mult=[isqrt(k*budget_sq) for k in ks]
    if all(m*m==k*budget_sq for m,k in zip(mult,ks)):
        return sum(mult)<=budget_sq
    for e in (8,16,32,64):
        shift=2*e
        lo=sum(isqrt(k<<shift) for k in ks)
        hi=lo+len(ks)
        if hi*hi<=budget_sq<<shift:return True
        if lo*lo>budget_sq<<shift:return False
    raise ArithmeticError((ks,budget_sq))

def brute(n,J):
    js=[sum(w) for w in product((0,1),repeat=n)]
    scores=[4**(n-j)*3**j for j in js]
    best=count=passed=0
    for ks in product(*(range(1+(1<<j)) for j in js)):
        count+=1
        if not compare_root_sum(ks,1<<J):continue
        passed+=1
        best=max(best,sum(m*k for m,k in zip(scores,ks)))
    assert best==4**(n-J)*3**J*(1<<J)
    return dict(n=n,J=J,vectors=count,feasible=passed,maximum=str(F(best,10**n)))

def main():
    assert not sys.flags.optimize
    numbers=[brute(n,j) for n in range(1,4) for j in range(n+1)]
    table=[exact(n,J) for n in range(1,11) for J in range(min(5,n)+1)]
    table.extend(exact(n,n//2) for n in [12,14,16])
    for row in table:
        if 2*row['J']==row['n']:
            assert F(row['verified_max_mass'])==F(6,25)**row['J']
    result={'brute_force':numbers,'knapsack_bounds':table}
    path=root/'data'/'budget.json'
    if '--write' in sys.argv:path.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
    else: assert result==json.loads(path.read_text(encoding='utf8'))
    print('OK',sum(x['vectors'] for x in numbers),'count vectors,',len(table),'knapsack optima')
    print('even n:',[(x['n'],x['denominator'],x['verified_max_mass']) for x in table if x['n']==2*x['J']])
if __name__=='__main__':main()
