"""Construct and invert value sets of nondegenerate integral Z_2 forms.

The class order is 1,3,5,7,2,6,10,14. None represents a missing class.
Blocks (g,a) stand for 2**a times g*x*x, x*y (g='H'), or
x*x+x*y+y*y (g='E'). Ranks above four use a short padding rule.
No third-party packages are needed. Run with Python 3.10+.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from json import dumps

EMPTY=(None,)*8
UNITS=(1,3,5,7)
COST={1:1,3:1,5:1,7:1,'H':2,'E':2}


def valid(t):
    return (len(t)==8 and any(x is not None for x in t) and
            all(x is None or (type(x) is int and x>=0 and x%2==i//4)
                for i,x in enumerate(t)))


def density(t):
    """Avoid this expansion for very large binary-encoded valuations."""
    assert valid(t)
    return sum((Fraction(1,6<<a) for a in t if a is not None),Fraction())


def block(g,a):
    assert g in COST and type(a) is int and a>=0
    if g=='H':
        return tuple(a+(a-i//4)%2 for i in range(8))
    return tuple(a if (a-i//4)%2==0 and g in ('E',2*(i%4)+1) else None for i in range(8))


def outputs(residue,parity):
    return tuple((4*((parity+d)%2)+i,d)
                 for d in range(5)for i,u in enumerate(UNITS)
                 if ((u<<d)-residue)%8==0)


EXT={(r,p):outputs(r,p) for r in range(8)for p in (0,1)}


@lru_cache(200000)
def pair(u,a,v,b):
    """Cross terms involving two unit residues and their threshold orders."""
    ans=[]
    for t in range((b-a)%2,3,2):
        m=max(a,b-t)
        for i,d in EXT[(u+(v<<t))%8,m%2]:
            ans.append((i,m+d))
        if t:
            m=max(b,a-t)
            for i,d in EXT[(v+(u<<t))%8,m%2]:
                ans.append((i,m+d))
    return tuple(ans)


def combine(A,B):
    """Minkowski sum. Each class is an entire infinite tail of unit cosets."""
    out=list(A)
    for j,b in enumerate(B):
        if b is None:continue
        if out[j] is None or b<out[j]:out[j]=b
        for i,a in enumerate(A):
            if a is None:continue
            for k,t in pair(2*(i%4)+1,a,2*(j%4)+1,b):
                if out[k] is None or t<out[k]:out[k]=t
    return tuple(out)


def table(seq):
    ans=EMPTY
    for g,a in seq:
        ans=combine(ans,block(g,a))
    return ans


def scaled(t,m):
    if m%2:t=t[4:]+t[:4]
    return tuple(None if x is None else x+m for x in t)


def contained(part,target):
    return all(x is None or (y is not None and x>=y)for x,y in zip(part,target))


def candidates(t):
    finite=[v for v in t if v is not None]
    low=min(finite)
    high=max(finite)
    exps={high+3,high+4}
    for v in finite:
        exps.update(range(max(low,v-5),v+3))
    return tuple(sorted(exps))


def inverse(t,n):
    """Return a tuple of blocks of rank min(n,4), or None if impossible.

    A rank-four witness for n>4 is extended as in pad_rule.
    The integer operations in this function never construct 2**max(t).
    """
    t=tuple(t)
    if type(n) is not int or n<1 or not valid(t):return None
    if t.count(None) not in ((7,),(4,0),(1,0),(0,))[min(4,n)-1]:return None
    low=min(v for v in t if v is not None)
    goal=scaled(t,-low)
    pools=[(g,a,block(g,a)) for a in candidates(goal)for g in COST
           if COST[g]<=n and contained(block(g,a),goal)]

    @lru_cache(120000)
    def search(start,rank,part):
        if rank==0:return () if part==goal else None
        for i in range(start,len(pools)):
            g,a,u=pools[i]
            if part==EMPTY and a:break
            if COST[g]>rank:continue
            new=combine(part,u)
            if not contained(new,goal):continue
            if rank==COST[g] and new!=goal:continue
            tail=search(i,rank-COST[g],new)
            if tail is not None:return ((g,a),)+tail
        return None

    seq=search(0,min(4,n),EMPTY)
    search.cache_clear()
    if seq is None:return None
    actual=tuple((g,a+low)for g,a in seq)
    assert table(actual)==t and sum(COST[g]for g,_ in actual)==min(n,4)
    return actual


def pad_rule(seq,n):
    """A compact output for arbitrary rank. Pad by this many scaled lines."""
    count=n-sum(COST[g]for g,_ in seq)
    assert count==0 or (count>0 and n-count==4)
    return dict(core=seq,extra_lines=count,scale=max(a for _,a in seq))


def decompositions(q):
    """Unordered expansions of q as at most eight 2**(-j), j>=0."""
    if q<=0 or q.denominator.bit_count()!=1 or q.numerator.bit_count()>8:return
    digits=[]
    m=q.numerator
    d=q.denominator.bit_length()-1
    while m:
        bit=m & -m
        digits.append(d-(bit.bit_length()-1))
        m-=bit
    level={tuple(sorted(digits))}
    while level:
        onward=set()
        for x in sorted(level):
            if min(x)>=0:yield x
            if len(x)==8:continue
            for i,v in enumerate(x):
                if i and x[i-1]==v:continue
                onward.add(tuple(sorted(x[:i]+(v+1,v+1)+x[i+1:])))
        level=onward


def row(values):
    if len(values)>4:return ()
    return tuple(sorted(set(permutations(tuple(values)+(None,)*(4-len(values)))),
                        key=lambda t:tuple(-1 if x is None else x for x in t)))


def density_inverse(d,n):
    d=Fraction(d)
    if not 0<d<=1 or type(n) is not int or n<1:return None
    # In rank four or higher the image is a finite union of residue classes.
    if n>=4 and d.denominator.bit_count()!=1:return None
    size=({1},{4,8},{7,8},{8})[min(n,4)-1]
    for exps in decompositions(6*d):
        if len(exps) not in size:continue
        a=row([x for x in exps if not x%2])
        b=row([x for x in exps if x%2])
        for u in a:
            for v in b:
                t=u+v
                seq=inverse(t,n)
                if seq is not None:
                    assert density(t)==d
                    return t,seq
    return None


def cli():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--rank',required=True,type=int)
    choices=parser.add_mutually_exclusive_group(required=True)
    choices.add_argument('--density',type=Fraction)
    choices.add_argument('--table',help='Eight comma separated orders. Use - for infinity.')
    ns=parser.parse_args()
    if ns.table is not None:
        t=tuple(None if v=='-' else int(v)for v in ns.table.split(','))
        seq=inverse(t,ns.rank)
    else:
        result=density_inverse(ns.density,ns.rank)
        t,seq=result if result else (None,None)
    if seq is None:print('No such table or density in this rank.')
    else:print(dumps(dict(table=t,rank=ns.rank,form=pad_rule(seq,ns.rank)),indent=2))


if __name__=='__main__':cli()
