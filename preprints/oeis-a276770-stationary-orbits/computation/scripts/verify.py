"""Python >= 3.10. Finite consistency checks only."""
from hashlib import sha256
from math import gcd, isqrt, log
from fractions import Fraction
from pathlib import Path
import sys
if not __debug__:
    raise SystemExit("run this script without -O")
root = Path(__file__).resolve().parents[1]
for row in (root / "verification" / "SHA256SUMS").read_text(encoding="utf8").splitlines():
    ref, name = row.split("  ",1)
    assert sha256((root / name).read_bytes()).hexdigest() == ref, name
N = 1_000_000
least = list(range(N+1))
for i in range(2,1+isqrt(N)):
    if least[i] == i:
        for j in range(i*i,N+1,i):
            if least[j] == j: least[j] = i
steps = [0]*(N+1)
tot = 0
for n in range(5,N+1):
    p = least[n]
    if p != n:
        m = n//p+p
        assert 5 <= m < n and 2*m <= n+4
        steps[n] = steps[m]+1
    tot += steps[n]
    if n in (100,1000,10000,100000,1000000):
        print(n,tot,"ratio = %.9f"%(2*tot/(n*log(n))))
assert tot == 7_015_167
def word(n):
    w=[]
    while least[n] < n:
        p=least[n]
        w.append(p)
        n=n//p+p
    return w
assert word(14) == [2,3,2] and word(5)==[]
def strip(A,B):
    while A>1:
        g=gcd(A,B)
        assert 2 <= g <= N
        p=least[g]
        A,B=A//p,B//p-p
        yield p
    assert B==0
def check_residues(w,q):
    # Independent enumeration of all q-ary lifts of the initial residue.
    # Suffix sets are compared with the algorithm of section 2.
    allowed = set(range(q))
    initial = {z:z for z in range(q)}
    cost = Fraction(1)
    hitden = 1
    tests = 0
    for p in w:
        h=len(allowed)
        assert h
        if p==q:
            assert 0 in allowed
            cost/=h
            hitden*=q
            allowed=set(range(q))
            initial={z:z for z in range(q)}
            tests+=1
        else:
            if p>q:
                tests+=1
                if 0 in allowed:
                    cost*=Fraction(h-1,h)
                    allowed.remove(0)
            ip=pow(p,-1,q)
            allowed={(ip*z+p)%q for z in allowed}
            initial={u:next(b for b in range(q) if (p*b-p*p-z)%q==0)
                     for u,z in initial.items() if z or p<q}
            assert set(initial.values())==allowed
        assert allowed and cost==Fraction(len(allowed),q*hitden)
    return tests
wcount=rcount=tests=0
for n in range(5,20_001):
    w=word(n)
    assert len(w)==steps[n]
    A,B,x=1,0,n
    for j,p in enumerate(w,1):
        x=x//p+p
        B+=A*p*p
        A*=p
        assert n==A*x-B and A<=N
        assert list(strip(A,B))==w[:j]
        assert 0<B <= 2*A*max(w[:j])
        wcount+=1
    if n<=2500:
        for q in [2,3,5,7,11,13,17,19]:
            tests+=check_residues(w,q)
            rcount+=1
for q in range(2,500):
    if least[q]!=q:continue
    # Scale the hit mass to 1. The stationarity equations yield the flows below.
    c=Fraction(0)
    info=Fraction(0)
    for h in range(1,q+1):
        u=Fraction(h,q)
        assert u*Fraction(h-1,h)==c
        c+=u/h
        info+=u
    assert c==1 and info==Fraction(q+1,2)
print("verified prefixes",wcount,"residue paths",rcount,"tests",tests)
print("Finite checks passed. No test of the limiting conjecture is possible here.")