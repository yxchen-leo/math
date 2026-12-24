"""Exact local linear algebra for A351871. Python 3.10+, no dependencies.

Every space is given by equations (rows). Dropping arbitrary constraints such
as the inequality of two colors can only enlarge the set that we project.
"""
from itertools import product
from functools import cache
from math import gcd
from collections import defaultdict

signs = [s for s in product((1,-1),repeat=4)
         if all(x+y >= 0 for x,y in zip(s,s[1:]))]
states = sorted({s[:3] for s in signs},reverse=True)

def splits(xs=tuple(range(6))):
    if not xs:
        yield ()
    else:
        for yes in product((False, True),repeat=len(xs)-1):
            left = (xs[0],)+tuple(x for x,b in zip(xs[1:],yes) if b)
            right = tuple(x for x in xs if x not in left)
            if len(left)>=2:
                for t in splits(right):
                    yield (left,)+t

def possible(block,s):
    # Before taking signs, combine any complete pairs.
    a,b,d,v=s
    t=(a,b,b,d,-d,-v)
    val=set()
    for i in (0,2,4):
        if i in block and i+1 in block:
            val.add(-1 if i==4 else 1)
        else:
            val.update(t[j] for j in (i,i+1) if j in block)
    return len(val)==2

def norm(row):
    den=gcd(*row)
    if den==0:return ()
    if next(x for x in row if x)<0: den=-den
    return tuple(x//den for x in row)

def echelon(rows):
    rows=[r for r in rows if any(r)]
    if not rows:return ()
    for j in range(len(rows[0])):
        if any(r[j] for r in rows):break
    base=norm(next(r for r in rows if r[j]))
    def eliminate(r,s,p):
        return norm(tuple(s[p]*x-r[p]*y for x,y in zip(r,s))) if r[p] else r
    tail=echelon([eliminate(r,base,j) for r in rows])
    for s in tail:
        base=eliminate(base,s,next(i for i,x in enumerate(s) if x))
    return (base,)+tail

# Coordinates in this order: R G A D R' G' A' D'.
# R'=G,   D+A'+G=2G',  V=D'-A'.
glue=((0,1,0,0,-1,0,0,0),(0,1,0,1,0,-2,1,0))
weights=((0,0,1,0,0,0,0,0),(-1,2,0,0,0,0,0,0),
         (0,)*8,(0,0,0,1,0,0,0,0),
         (0,1,0,0,0,0,-1,0),(0,1,0,0,0,0,-1,1))

@cache
def arcs(s):
    return tuple(glue+tuple(tuple(x-y for x,y in zip(weights[j],weights[b[0]]))
                             for b in p for j in b[1:])
                 for p in splits() if all(possible(b,s) for b in p))

def add(family,M):
    # Containment of solution sets reverses containment of equation spaces.
    if any(len(N)<=len(M) and echelon(M+N)==M for N in family):return
    family.difference_update({N for N in family if len(M)<=len(N) and echelon(M+N)==N})
    family.add(M)

def propagate(n,back):
    fields={s:{()} for s in states}
    for _ in range(n):
        reduced=defaultdict(set)
        for s in signs:
            before,after=(s[1:],s[:3]) if back else (s[:3],s[1:])
            for arc in arcs(s):
                terms=tuple(r[4:]+r[:4] for r in arc) if back else arc
                for M in fields[before]:
                    cols=echelon(terms+tuple(r+(0,)*4 for r in M))
                    N=tuple(r[4:] for r in cols if not any(r[:4]))
                    add(reduced[after],N)
        fields=reduced
        print("right" if back else "left",*[len(fields[s]) for s in states])
    return fields

def main():
    assert len(list(splits()))==41
    print("partitions by sign",[(s,len(arcs(s))) for s in signs])
    L=propagate(5,False)
    R=propagate(2,True)
    target=((1,0,0,0),(0,1,0,0),(0,0,1,-1))
    for s in states:
        family=set()
        for p in L[s]:
            for q in R[s]:
                M=echelon(p+q)
                assert echelon(M+target)==M
                add(family,M)
        print(''.join('+' if x==1 else '-' for x in s),sorted(family))
        assert len(family)==1
        assert {len(m) for m in family}=={3 if s[0]==s[2] else 4}
    print('All five triples force R=G=0 and A=D.')
if __name__=='__main__':main()
