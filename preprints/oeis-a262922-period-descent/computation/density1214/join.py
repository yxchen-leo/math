"""Merge short lists of alternative CRT certificates per base class.
Union probabilities are exact. Sorted order is mandatory on each table.
"""
from fractions import Fraction
from collections import defaultdict
from itertools import combinations,groupby
from math import prod
from pathlib import Path
from audit import check,records,require
import sys

def weight(boxes):
    qv=defaultdict(set)
    for b in boxes:
        for q,v in b:
            qv[q].add(v)
    return Fraction(prod(q-len(v) for q,v in qv.items()),prod(qv))

def union(boxes):
    return sum(((-1)**(i+1)*weight(g) for i in range(1,len(boxes)+1)
                for g in combinations(boxes,i)),Fraction())

def verify(path):
    total=[Fraction(),Fraction()]
    n=w=m=0
    last=-1
    for (U,r),rows in groupby(records(path),lambda t:t[:2]):
        if n==0:
            base=U
        require(U==base and r>last,'ordering or modulus',r)
        last=r
        boxlist=[]
        for _,_,a,H,J,bans in rows:
            p,c,stop=check(U,r,a,H,J,bans)
            require(p==weight([bans]),r)
            boxlist.append(bans)
            w+=c
            m+=1
        total[r&1]+=union(boxlist)
        n+=1
        if n%2500==0:
            print('residues',n,'rows',m,'states',w,'r',r,flush=True)
    require(n>0,'empty table')
    s=sum(total)/(2*U)
    print('base modulus',2*U,'residues',n,'certificates',m,'states',w)
    print('density',s)
    print('floors times 10^12: total, even conditional, odd conditional',
          *[int(10**12*x) for x in (s,total[0]/U,total[1]/U)],flush=True)

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('boxes.txt.gz'))

