"""Independent verifier for a two-level collection of alternative exclusions.
To check everything run python density1214/sieve_union.py table.gz
No search binaries, cached cutoffs or floating point arithmetic are used."""
from pathlib import Path
from itertools import groupby
from collections import defaultdict
from math import prod
from fractions import Fraction
from audit import check, next_power, require
import gzip,sys

def union(boxes):
    """Each box is a conjunction of avoided residues. Remove contained boxes
    and apply exact inclusion-exclusion to what remains."""
    minimal=[]
    for b in sorted(map(frozenset,boxes),key=len):
        if any(a<=b for a in minimal):
            continue
        minimal.append(b)
    terms={frozenset():1}
    for b in minimal:
        for A,c in list(terms.items()):
            z=A|b
            terms[z]=terms.get(z,0)-c
    result=Fraction(1)
    for z,c in terms.items():
        if not c:continue
        counts=defaultdict(int)
        for p,v in z:counts[p]+=1
        result-=Fraction(c*prod(p-k for p,k in counts.items()),prod(counts))
    require(0<=result<=1)
    return result

def conditional(base,rr,m,q):
    return [[(p,v) for p,v in b if p!=q] for b in base if (q,rr%m) not in b]

def contribution(base,lifts,U,q,r):
    """Conditional density at r, including any upgrades for k=0..q-1."""
    m=next_power(q,U)
    start=union(base)
    s=q*start
    for k,rows in lifts.items():
        require(0<=k<q,r,k)
        old=conditional(base,r+2*U*k,m,q)
        s+=union(old+rows)-union(old)
    require(start<=s/q<=1,r)
    return start,s/q

def rows(f):
    for line in f:
        if not line.strip():continue
        x=line.split()
        r,k,a,H,J=map(int,x[:5])
        require(len(x)>=5)
        yield r,k,a,H,J,[tuple(map(int,s.split(':'))) for s in x[5:]]

def verify(path):
    with (gzip.open if str(path).endswith('.gz') else open)(path,'rt',encoding='ascii') as f:
        mark,u,v,*_=next(f).split()
        require(mark=='#' and u.startswith('U=') and v.startswith('q='))
        U=int(u[2:])
        q=int(v[2:])
        require(U>0 and U%2)
        next_power(q,U)
        n=w=up=m=t=0
        base_total=Fraction()
        total=[Fraction(),Fraction()]
        last=-1
        for r,group in groupby(rows(f),lambda x:x[0]):
            require(last<r<2*U,r)
            last=r
            base=[]
            lifts=defaultdict(list)
            for _,k,a,H,J,bans in group:
                if k==-1:
                    p,c,_=check(U,r,a,H,J,bans)
                    base.append(bans)
                else:
                    require(0<=k<q,k)
                    p,c,_=check(U*q,r+2*U*k,a,H,J,bans)
                    lifts[k].append(bans)
                    up+=1
                require(p==union([bans]))
                w+=c
                m+=1
            start,inc=contribution(base,lifts,U,q,r)
            base_total+=start
            total[r&1]+=inc
            n+=1
            t+=len(lifts)
            if n%2500==0:print('residues',n,'r',r,'rows',m,'states',w,flush=True)
    require(n>0,'empty')
    s=sum(total)/(2*U)
    print('base',2*U,'lift',q,'residues',n,'rows',m,'lifted residues',t,'lifted rows',up,'states',w)
    print('density',s)
    print('floors times 10^12: total, even conditional, odd conditional, base only',
          *[int(10**12*x) for x in (s,total[0]/U,total[1]/U,base_total/(2*U))],flush=True)
    return s

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('union.txt.gz'))
