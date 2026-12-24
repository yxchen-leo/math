"""Exact verifier for 0.552 and 0.553. Python 3.10+, standard library."""
from itertools import product
from pathlib import Path
import json

# Class representatives are (number of heaps, number of B, number of C + 2 * number of D).
# 0,1: only A. 2,3: a single C and otherwise A. 4..7: regular.
REPS = [(0,0,0), (1,0,0), (1,0,1), (2,0,1),
        (2,2,0), (1,0,2), (2,1,0), (1,1,0)]
P = {1,4}

def cls(n,b,w):
    if b == 0 and w == 0:
        return n % 2
    if b == 0 and w == 1:
        return 2 + (1-n%2)
    return 4 + n%2 + 2*(b%2)

def mul(i,j):
    return cls(*(a+b for a,b in zip(REPS[i],REPS[j])))

def heap(h):
    assert h >= 0
    if h == 0:
        return 0
    if (h-1)%6 >= 3:
        return 7
    if h in (1,2,3,7,8):
        return 1
    if h in (9,13,15):
        return 2
    return 5

def certificate():
    return dict(kind="monoid",product=[[mul(i,j) for j in range(8)] for i in range(8)],
                P_classes=sorted(P),heap_prefix=list(map(heap,range(1,16))),
                heap_period=list(map(heap,range(16,22))))

def options(h,code):
    # An ordered split counts once for each order. Duplicate options do not matter.
    for r,digit in enumerate(code,1):
        left=h-r
        if left == 0 and digit & 1:
            yield 0
        if left > 0 and digit & 2:
            yield heap(left)
        if digit & 4:
            for x in range(1,left):
                yield mul(heap(x),heap(left-x))

def check(code):
    R = range(8)
    assert all(mul(0,i) == i and mul(i,j) == mul(j,i) for i,j in product(R,repeat=2))
    assert all(mul(mul(i,j),k)==mul(i,mul(j,k)) for i,j,k in product(R,repeat=3))
    assert len({tuple(mul(i,t) in P for t in R) for i in R}) == 8
    # For h >= 44, every split of h+6 leaves at least one part >=22.
    # That part can shrink by 6. Conversely a split of h has a part >=16.
    # Single remainders and the source itself are already in the period.
    def gen(h):
        return heap(h),frozenset(options(h,code))
    gens={gen(i) for i in range(1,50)}
    assert all(gen(i)==gen(i+6) for i in range(44,50))
    levels=[(0,frozenset())]
    seen=set(levels)
    for s,t in levels:
        assert (s in P)==(bool(t) and not (t & P))
        for h,choices in gens:
            nxt=mul(s,h),frozenset({mul(v,h) for v in t}|{mul(s,w) for w in choices})
            if nxt not in seen:
                levels.append(nxt)
                seen.add(nxt)
    assert {s for s,_ in seen}==set(R)
    # Every heap a >= 22 and b >= 4. Either identity permits arbitrary extra heaps.
    # Representatives after a=22 and b=22 cover all residues, before and after shifting.
    assert all(heap(a)==heap(a-6) for a in range(22,28))
    for a,b in product(range(22,28),range(4,28)):
        assert mul(heap(a),heap(b))==mul(heap(a-3),heap(b-3))
    print('0.'+''.join(map(str,code)),len(gens),'heap profiles,',len(seen),
          'position profiles, 8 distinct classes. PASS')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for digit in (2,3):
        check((5,5,digit))
    file=Path(__file__).with_name('liang552-553.json')
    assert json.loads(file.read_bytes()) == certificate()
