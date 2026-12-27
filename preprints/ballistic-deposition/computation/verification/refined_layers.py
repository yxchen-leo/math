"""Exact upper and lower comparisons for dimensions 6 and 7."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from subprocess import check_output
import sys
from high_bounds import log_lb

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

TIMES={5:20564421930, 6:17933297536, 7:15941043220}


def prove(d,q,lam):
    letters=range(-d,d+1)
    unit={a:tuple(int(i==abs(a))*(1 if a>0 else -1) for i in range(1,d+1))
          for a in letters}
    states=[(a,b) for a,b in product(letters,repeat=2) if not a or b!=-a]
    index={pair:i for i,pair in enumerate(states)}
    S=10**12
    rows=[]
    for a,b in states:
        silent={unit[0],unit[a],unit[b]}
        L=lam+len(silent)
        row=[]
        for c in letters:
            if c and -c in (a,b):
                continue
            weight=q if c in (0,1) else 1/q if c==-1 else F(1)
            G=0
            if unit[c] not in silent:
                second={tuple(x+y for x,y in zip(unit[c],unit[t])) for t in (a,b)}
                G=len(second-silent)
            factor=(1-G/((L+1)*(L+G)))/L
            row.append((index[(b,c)],-((-S*weight*factor)//1)))
        rows.append(row)
    def times(p):
        return [sum(w*p[i] for i,w in row) for row in rows]
    p=[S]*len(states)
    for _ in range(20):
        v=times(p)
        p=[z*S//v[0] for z in v]
    assert min(p)>0
    surplus=min(S*a-b for a,b in zip(p,times(p)))
    assert surplus>0
    print("dimension",d,"rows",len(states),"minimum surplus",F(surplus,S*S))


if __name__=='__main__':
    if len(sys.argv)>1:
        assert len(sys.argv)==2
        lines=check_output([str(Path(sys.argv[1]).resolve())],text=True).splitlines()
        assert len(lines)==len(TIMES)
        assert dict(tuple(map(int,line.split())) for line in lines)==TIMES
        print("All three refined C99 recurrences passed.")
    else:
        print("Using tabulated times. Supply the C99 executable to recompute them.")
    for d,q in [(6,F(49,10)),(7,F(11,2))]:
        target=sum(F(10**11,TIMES[h]) for h in (d-1,d))*log_lb(q)
        lam=F((target*10000)//1-1,10000)
        assert 0<lam<target
        prove(d,q,lam)
