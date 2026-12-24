"""Six-digit replay of the digit profiles and a coarser rational peak check.
Run after verify_54.py. The error estimates for nontrivial moduli remain shared.
"""
from fractions import Fraction
from math import gcd,prod
from itertools import combinations
import numpy as np
import sys

import verify_progressions as v
import verify_107_109 as old
from layers54 import (K,R45,R52,R60,P45,P63,M,Q,T,L,STEP,W,G,CREDIT,arrays,extcaps)

BLOCK=400_000_000
assert BLOCK==2*STEP

def six(lib,b):
    n=(max(b.values())//BLOCK+1)
    data=np.zeros((n,4,126),dtype=np.int64)
    weights=arrays()[0]
    for multi in (False,True):
        wanted=[(i,s) for i,s in zip(*np.where(weights)) if (i==3)==multi]
        if len(wanted)%2:wanted+=[wanted[-1]]
        for t in range(0,len(wanted),2):
            (i,s),(j,w)=wanted[t:t+2]
            obj=v.DecimalCounts(lib,n*BLOCK-1,int(s),int(w),0,multi)
            for index,(dest,z) in enumerate(((i,s),(j,w))):
                if index and s==w:continue
                h=obj.base[:,index].astype(np.int64)
                if multi:
                    a=h.reshape(n,2,3,63)
                    # S is divisible by 9. In this counter the 3-class is
                    # the valuation of x/9. Drop 27|x when x is even.
                    assert z%9==0
                    a[:5000,:,1:,np.array(G[:63])%2==0]=0
                    h=a.sum(axis=2).reshape(n,126)
                data[:,dest]+=weights[dest,z]*h
            del obj
        print('six digit channels',multi,flush=True)
    assert list(map(int,data.sum(axis=(0,2))))==[596901253471250,430982935346813,167988446985298,465449743050138]
    return data

def law(g,b,k):
    # Directly sum the full list of single, pair and triple coefficients
    # at each possible cap, with the minimum taken at every intersection.
    t={1:0}
    for e,h in b.items():
        if e% (3*k)==0:continue
        p=e//gcd(e,g*k)
        if gcd(p,W)>1:continue
        assert p==1 or (p>=13 and all(p%q for q in range(2,p)))
        t[p]=max(t.get(p,0),h)
    m=t.pop(1)
    ext={p:h for p,h in t.items() if h>m}
    weights={}
    for i in (1,2,3):
        for a in combinations(ext,i):
            stop=min(ext[p] for p in a)
            weights[stop]=weights.get(stop,0)+Fraction((-1)**(i+1),prod(a))
    weights[m]=1-sum(weights.values())
    out=[]
    mass=Fraction(0)
    for h in sorted(weights,reverse=True):
        assert weights[h]>=0
        mass+=weights[h]
        out.append((mass,h//BLOCK+1 if h else 0))
    return out

def column(g,b,data):
    # Directly bound each successive interval of constant volume coefficient.
    # Use a common error allowance at both endpoints and a coarser grid.
    left=np.arange(len(data),dtype=np.int64)*BLOCK
    right=left+BLOCK
    tab=np.zeros((len(data)+1,3),dtype=np.int64)
    tab[1:,0]=data[:,0].cumsum()
    tab[2:]-=data[:-1,1:].cumsum(axis=0)
    den=W//g
    phi=den
    for p in [2,5,7,11]:
        if den%p==0:phi-=phi//p
    def add(col,price,div,low,high):
        if low>=high:return
        x=np.clip(right if price>0 else left,low,high)-low
        # 32 dominates the two Mobius endpoint errors in every cell.
        num=phi*x
        value=(num//(W*div)) + (33 if price>0 else -32)
        tab[1:,col]+=price*value
    if gcd(g,70)==1:
        add(0,CREDIT,1,0,max(b.values()))
        add(0,-CREDIT,3,0,max(b.values()))
        add(1,CREDIT,3,0,max(b.values()))
    if g%2:
        add(2,2*P63,9,0,b[63] if g%7==0 else 0)
        add(2,2*P45,9,b[63] if g%7==0 else 0,b[45] if g%5==0 else 0)
    else:
        stops=sorted(set([0,L]+[b[e] for e in b if e%9==0 and e%27 and b[e]<L]))
        for u,t in zip(stops,stops[1:]):
            possible=set(e for e in b if e%9==0 and e%27 and (9*g)%e==0 and b[e]>=t)
            add(2 if possible else 1,K,27,u,t)
            if possible and possible<={36,72}:
                add(1,Q,9,u,t)
                add(2,-Q,9,u,t)
    return tab

def check(data,b):
    answer=Fraction(0)
    for j,g in enumerate(G):
        table=column(g,b,data[:,:,j])
        laws=[law(g,b,k) for k in (1,3,9)]
        borders=sorted({Fraction(0),*(t for r in laws for t,_ in r)})
        for lo,hi in zip(borders,borders[1:]):
            i,k,h=[next(l for t,l in a if t>lo) for a in laws]
            assert i<=k<=h
            # Optimize backwards from the largest layer.
            last=np.maximum.accumulate(table[:h+1,2][::-1])[::-1]
            middle=np.maximum.accumulate((last[:k+1]+table[:k+1,1])[::-1])[::-1]
            maximum=int((middle[:i+1]+table[:i+1,0]).max())
            answer+=(hi-lo)*maximum
    return (answer.numerator+answer.denominator-1)//answer.denominator

def run(lib):
    raw,ys=old.candidates(old.baselines())
    b=v.replay_cuts(old.tighten({e:t//e*e for e,t in raw.items()},ys,18))
    data=six(lib,b)
    result=check(data,b)
    print('coarser six digit peak',result,flush=True)
    # These inputs are from the other check. Only the ideal peak is replaced.
    supply=(83_043_842_252_593+4_503_206_384+42_714_668_500+663_335_645_373+result)//2500
    print('six digit check with shared errors',L//54,'>',supply,flush=True)
    assert supply<L//54

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not turn off assertions.')
    if len(sys.argv)==3 and sys.argv[1]=='--compiled':
        run(v.load_counter(sys.argv[2]))
    else:
        v.compile_and_verify('progression_counts.c',__file__)
