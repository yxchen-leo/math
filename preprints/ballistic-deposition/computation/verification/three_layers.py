"""Check all 23 comparisons in dimensions 8 through 30.
Supply the compiled three_layers executable to recompute the lower bounds.
"""
from fractions import Fraction as F
from pathlib import Path
from subprocess import check_output
import sys
from high_bounds import log_lb

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

TIMES = {
    7: 16678779659, 8: 15008631859, 9: 14170188970, 10: 13103555812,
    11: 12145753956, 12: 11333060994, 13: 10670822183, 14: 10054975284,
    15: 9544325502, 16: 9405023798, 18: 8574219555, 20: 7892381754,
    22: 7321388535, 24: 6834807961, 26: 6414966493, 28: 6048314406,
    29: 5879363148,
}


def lower(d):
    return max(F(10**11,TIMES[k]) for k in TIMES if k<=d)


def canonical(a,b):
    """Keep the first coordinate fixed. Permute and reflect the others."""
    if abs(a)>=2:
        if b==a:
            return (2,2)
        if abs(b)>=2:
            assert b!=-a
            return (2,3)
        return (2,b)
    return (a,2) if abs(b)>=2 else (a,b)


def prove(d,q,lam):
    pairs = [(a,b) for a in range(-d,d+1) for b in range(-d,d+1)
             if not a or b!=-a]
    states = sorted(set(canonical(a,b) for a,b in pairs))
    index = {p:i for i,p in enumerate(states)}
    assert len(states)==15
    S = 10**12
    matrix = []
    for a,b in states:
        row = [F(0)]*len(states)
        for c in range(-d,d+1):
            if c and -c in (a,b):
                continue
            # Letter +1 is a spatial step in the negative first direction.
            weight = q if c in (0,1) else 1/q if c==-1 else F(1)
            silent = 1 + int(b!=0) + int(c!=0 and c!=b)
            row[index[canonical(b,c)]] += weight/(lam+silent)
        matrix.append([-((-x*S)//1) for x in row])

    def multiply(v):
        return [sum(x*y for x,y in zip(row,v)) for row in matrix]
    p=[S]*len(states)
    for _ in range(17):
        w=multiply(p)
        p=[x*S//w[0] for x in w]
    assert min(p)>0
    gap = min(S*x-y for x,y in zip(p,multiply(p)))
    assert gap>0
    # Recheck every uncompressed row against the same lifted vector.
    for a,b in pairs:
        v=p[index[canonical(a,b)]]
        nums = [0,0,0,0]
        for c in range(-d,d+1):
            if c!=0 and (c==-a or c==-b):
                continue
            r=len({0,b,c})
            factor = q.numerator**2 if c in (0,1) else (
                q.denominator**2 if c==-1 else q.numerator*q.denominator)
            nums[r] += factor*p[index[canonical(b,c)]]
        assert sum(nums[i]/(lam+i) for i in range(1,4)) < v*q.numerator*q.denominator
    return F(gap,S*S)


def check():
    margins=[]
    for d in range(8,31):
        q=F(d+4,2)
        target=(lower(d)+lower(d-1))*log_lb(q)
        lam=F((target*10000)//1-1,10000)
        assert 0<lam<target
        margins.append((prove(d,q,lam),d))
    gap,d=min(margins)
    print("23 comparisons and all full matrix rows passed")
    print("minimum scaled surplus at dimension",d,">=",F((gap*10**8)//1,10**8))


if __name__=="__main__":
    if len(sys.argv)>1:
        assert len(sys.argv)==2
        lines=check_output([str(Path(sys.argv[1]).resolve())],text=True).splitlines()
        assert len(lines)==len(TIMES)
        assert dict(tuple(map(int,line.split())) for line in lines)==TIMES
        print("C99 recurrence verified for all",len(TIMES),"dimensions")
    else:
        print("Using tabulated times. Supply the C99 executable to recompute them.")
    check()
