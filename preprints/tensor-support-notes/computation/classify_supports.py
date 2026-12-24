"""Exact verification for all binary four-way supports. Python 3.10+, no extra packages."""
from itertools import combinations, product, permutations
from collections import Counter
from math import prod, factorial
from pathlib import Path
import json

W=range(16)
def bits(i):
    return tuple((i>>j)&1 for j in (3,2,1,0))
def dot(a,b):
    return sum(v*w for v,w in zip(a,b,strict=True))
Y=[tuple(2*b-1 for b in bits(i)) for i in W]
def mask(s):return sum(1<<i for i in s)
def sub(a,b):return a & b == a
def labels(s):return [i for i in W if (s>>i)&1]
def balanced(a):
    return all(sum(Y[i][j] for i in a)==0 for j in range(4))
def norm_type(q):
    # each bipartition of four symbols is encoded by the two points on one side,
    # chosen to include q[0].
    return {tuple(i for i in q if bits(i)[j]==bits(q[0])[j]) for j in range(4)}

def audit():
    pairs=[mask(p) for p in combinations(W,2) if balanced(p)]
    quads=[q for q in combinations(W,4) if balanced(q) and not any(sub(p,mask(q)) for p in pairs)]
    assert all(len(norm_type(q))==3 for q in quads)
    quads=list(map(mask,quads))
    def half(w):return mask([i for i in W if dot(Y[i],w)>0])
    # A finite covering proof for the infeasible supports.
    halfspaces={}
    for w in sorted(product(range(-3,4),repeat=4),key=lambda u:sum(map(abs,u))):
        s=half(w)
        if s.bit_count()==8:halfspaces.setdefault(s,w)
    special=mask([0,3,5,9,14])
    exotic={mask(i^u for i in labels(special)):u for u in W}
    assert all((i in labels(special))==(dot(bits(i),(1,1,1,-1))%3==0) for i in W)
    # Positive barycentric coefficients on each exceptional simplex. Deleting any vertex is infeasible.
    for s,u in exotic.items():
        assert all(sum((2 if i^u==14 else 1)*Y[i][j] for i in labels(s))==0 for j in range(4))
        assert all(any(sub(s^(1<<i),h) for h in halfspaces) for i in labels(s))
    cls=Counter()
    table={}
    for s in range(1<<16):
        pair=any(sub(t,s) for t in pairs)
        quad=any(sub(t,s) for t in quads)
        sep=any(sub(s,h) for h in halfspaces)
        special_case=s in exotic
        assert int(pair or quad)+int(sep)+int(special_case)==1, labels(s)
        kind='diagonal' if pair else 'four' if quad else 'unstable_support' if sep else 'mod_three'
        cls[kind]+=1
        table[s]=kind
    obstructed={s for s,k in table.items() if k in ('unstable_support','mod_three')}
    max_obstructed={s for s in obstructed if not any(s|(1<<i) in obstructed for i in W if not s&(1<<i))}
    assert max_obstructed == set(exotic)|set(halfspaces)
    return {'total':sum(cls.values()),'support_counts':dict(cls),
        'minimal_sufficient':{'pairs':len(pairs),'balanced_quartets_without_pairs':len(quads)},
        'maximal_obstructions':{'strict_halfspaces':len(halfspaces),'exceptional_simplices':len(exotic)},
        'halfspace_witnesses':[{'labels':labels(s),'normal':w} for s,w in sorted(halfspaces.items())],
        'exceptional_witnesses':[{'labels':labels(s),'xor':u} for s,u in sorted(exotic.items())]}

def sign(v):
    return (-1)**sum(v[i]>v[j] for i in range(len(v)) for j in range(i+1,len(v)))
def direct(m,weights):
    # fix the first permutation by a simultaneous reindexing of rows
    n=2**m
    p=list(permutations(range(n)))
    result=0
    for b,c,d in product(p,repeat=3):
        z=1
        for r in range(n):
            for j in range(m):
                word=[(t>>j)&1 for t in (r,b[r],c[r],d[r])]
                z*=weights[dot((8,4,2,1),word)]
                if not z:break
            if not z:break
        if z:result+=sign(b)*sign(c)*sign(d)*z
    return factorial(n)*result

def check_small():
    s=[0,3,5,9,14]
    w=[1 if i in s else 0 for i in W]
    for m in [1,2]:
        assert direct(m,w)==0
        assert direct(m,[int(i in (0,15)) for i in W])==factorial(2**m)
        assert direct(m,[int(i in (0,12,11,7)) for i in W])==[0,24*8][m-1]
    mixed=[i+1 if i in s else (i-6)*7 for i in W]
    assert direct(2,mixed)%49==0

if __name__=='__main__':
    check_small()
    results=audit()
    print({k:v for k,v in results.items() if 'witnesses' not in k})
    f=Path(__file__).with_name('support_proof_data.json')
    raw=json.dumps(results,ensure_ascii=False,indent=1)+'\n'
    if f.exists():assert f.read_text(encoding='utf8')==raw
    else:f.write_text(raw,encoding='utf8')
