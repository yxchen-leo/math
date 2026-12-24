"""Finite checks of the one-dimensional voting argument and square identities."""
from itertools import product
from hashlib import sha256
from pathlib import Path
from random import Random
import sys

if not __debug__:
    sys.exit("run without -O")
root = Path(__file__).resolve().parents[1]
for row in (root / "verification/SHA256SUMS").read_text(encoding="utf8").splitlines():
    h, n = row.split("  ",1)
    assert sha256((root / n).read_bytes()).hexdigest()==h

def check(w):
    """-1 denotes a dirty bin. 0..5 are the rotations."""
    n=len(w)
    def rec(a,b):
        k=b-a
        v=w[a:b]
        if v.count(-1)*10>k:
            return (None,k)
        ms=[j for j in range(6) if v.count(j)*5>4*k]
        if len(ms)!=1:
            return False
        if k==1:
            return ms[0],0
        mid=(a+b)//2
        left=rec(a,mid)
        right=rec(mid,b)
        if not left or not right:return False
        stopped=0
        for c,num in [left,right]:
            assert c in (ms[0],None)
            stopped+=num
        assert k-v.count(ms[0])<=stopped<=10*v.count(-1)
        return ms[0],stopped
    answer=rec(0,n)
    return bool(answer and answer[0] is not None)

valid=total=0
for n in range(1,12):
    for w in product([-1,0,1],repeat=n):
        total+=1
        valid+=int(check(w))
print("enumerated words",total,"satisfying tested tree conditions",valid)
rng=Random(391508)
good=0
for _ in range(2800):
    n=rng.randrange(2,91)
    w=[rng.randrange(6)]*n
    for _ in range(rng.randrange(n//5+1)):
        w[rng.randrange(n)]=rng.choice([-1,-1,rng.randrange(6)])
    good+=int(check(w))
print("six-label tree samples accepted",good)
assert good>0
# Test exact flatness and integration of discrete C6 transitions.
cycles=0
for n in range(2,40):
    q=[[rng.randrange(6) for _ in range(n)]for _ in range(n)]
    h=[[ (q[i][j+1]-q[i][j])%6 for j in range(n-1)]for i in range(n)]
    v=[[ (q[i+1][j]-q[i][j])%6 for j in range(n)]for i in range(n-1)]
    for i,j in product(range(n-1),repeat=2):
        assert (h[i][j]+v[i][j+1]-h[i+1][j]-v[i][j])%6==0
        cycles+=1
    out=[[0]*n for _ in range(n)]
    for i in range(n):
        if i: out[i][0]=(out[i-1][0]+v[i-1][0])%6
        for j in range(n-1):
            out[i][j+1]=(out[i][j]+h[i][j])%6
    assert all((out[i][j]+q[0][0]-q[i][j])%6==0 for i,j in product(range(n),repeat=2))
print("square cycle checks",cycles)
print("These finite tests assume the label condition. The analytic argument is in Proof.md.")