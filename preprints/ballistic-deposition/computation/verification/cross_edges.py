"""Integer recurrence and rational path matrix for dimension five."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
from subprocess import check_output
import sys
from high_bounds import log_lb

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

TIMES={4:23589126763,5:20257871214}
D=5
Q=F(21,5)
S=10**13
letters=tuple(range(-D,D+1))
unit={a:tuple(int(i==abs(a))*(1 if a>0 else -1) for i in range(1,D+1))
      for a in letters}


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def dist(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))


def route(word):
    p=[unit[0]]
    h=[0]
    for c in word:
        p.append(plus(p[-1],unit[c]))
        h.append(h[-1]+int(c==0))
    return p,h


def good(word):
    p,h=route(word)
    return all(dist(p[a],p[b])+h[b]-h[a]>1
               for b in range(2,len(word)+1) for a in range(b-1))


@lru_cache(None)
def restrictions(word):
    """The gap is (t1,t2). A deadline b forbids rings up to t_(b-1)."""
    p,h=route(word)
    silent={p[1],p[2]}
    triggers={}
    for a in (0,1):
        for b in (3,4):
            # Restrict to directions appearing in this part of the word.
            steps=set(word[a:b])
            for s in steps:
                y=plus(p[a],unit[s])
                level=h[a]+int(s==0)
                if dist(y,p[b])<=1 and level+int(y==p[b])>=h[b]:
                    silent.add(y)
                for t in steps:
                    z=plus(y,unit[t])
                    if dist(z,p[b])<=1 and level+int(t==0)+int(z==p[b])>=h[b]:
                        row=triggers.setdefault(y,{})
                        row[z]=max(row.get(z,0),b)
    return p[1],silent,triggers


def expansion(word,carry):
    shift,silent,triggers=restrictions(word)
    def visit(blocked,factors):
        fresh=[]
        for y,targets in triggers.items():
            if y not in blocked and any(blocked.get(z,0)<b for z,b in targets.items()):
                fresh.append(targets)
        # Interval ends, or an effective first ring adds prohibitions.
        factors=factors+(len(blocked)+len(fresh),)
        following=frozenset(minus(z,shift) for z,b in blocked.items() if b==4)
        yield following,factors
        for targets in fresh:
            extended=blocked.copy()
            for z,b in targets.items():
                extended[z]=max(extended.get(z,0),b)
            assert extended!=blocked
            yield from visit(extended,factors)
    yield from visit({x:3 for x in silent.union(carry)},())


def verify(lam):
    # Use every signed word and every reachable carry, without symmetry reduction.
    states=[(w,frozenset()) for w in product(letters,repeat=3) if good(w)]
    index={z:i for i,z in enumerate(states)}
    @lru_cache(None)
    def factor(c,counts):
        v=Q if c in (0,1) else 1/Q if c==-1 else F(1)
        for n in counts:
            v/=lam+n
        return -((-v*S)//1)
    rows=[]
    for w,carry in states:
        row={}
        for c in letters:
            word=w+(c,)
            if not good(word):
                continue
            for following,factors in expansion(word,carry):
                key=(word[1:],following)
                if key not in index:
                    index[key]=len(states)
                    states.append(key)
                i=index[key]
                row[i]=row.get(i,0)+factor(c,factors)
        rows.append(tuple(row.items()))
    assert len(rows)==len(index)==len(states)
    def times(p):
        return [sum(p[j]*w for j,w in row) for row in rows]
    p=[S]*len(states)
    for _ in range(24):
        v=times(p)
        p=[a*S//v[0] for a in v]
    assert min(p)>0
    surplus=min(S*a-b for a,b in zip(p,times(p)))
    assert surplus>0
    print("rows",len(rows),"nonzero",sum(map(len,rows)))
    print("lambda",lam,"minimum surplus",F(surplus,S*S))


if __name__=='__main__':
    if len(sys.argv)>1:
        assert len(sys.argv)==2
        lines=check_output([str(Path(sys.argv[1]).resolve())],text=True).splitlines()
        assert len(lines)==len(TIMES)
        assert dict(tuple(map(int,line.split())) for line in lines)==TIMES
        print("Both cross-edge C99 recurrences passed.")
    else:
        print("Using tabulated times. Supply the C99 executable to recompute them.")
    target=sum(F(10**11,t) for t in TIMES.values())*log_lb(Q)
    lam=F((target*10000)//1-1,10000)
    assert 0<lam<target
    verify(lam)
