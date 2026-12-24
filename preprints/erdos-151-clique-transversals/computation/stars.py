"""Necessary endpoint profiles of an edge-minimal unsplittable graph.
For the edge vw, fix a valid coloring of the graph without vw, then
discard colors on all other spokes of v. Each surviving assignment
produces a bit pattern on the common neighbors of v,w. No pattern can
be constant, since the other spokes of w were kept fixed. Moreover
every pattern must agree with the fixed w pattern on both colors.
"""
from links import *
import math
from pathlib import Path
import json
from itertools import permutations

def antichain(S):
    U = []
    for s in sorted(set(S),key=int.bit_count):
        if s and all(t & s != t for t in U):
            U.append(s)
    return tuple(U)

@lru_cache(None)
def incompatible(t):
    return tuple(sum(1 << r for r in range(1 << t) if r & p and
        (~(r | p)) & ((1 << t)-1)) for p in range(1 << t))

@lru_cache(None)
def restricted(h, t):
    masks = []
    n = len(h)
    for i in range(n):
        masks.append(sum(1 << m for m in range(1 << n) if m >> i & 1))
    full = (1 << (1<<n)) - 1
    rows = [(full ^ (masks[i]&masks[j]), masks[i]|masks[j])
            for i in range(n) for j in bits(h[i]) if i<j]
    inc = incompatible(t)
    options = set()

    def add(z, cand):
        if not cand:
            return
        if z != len(rows):
            a, b = rows[z]
            add(z+1, cand & a)
            add(z+1, cand & b)
        else:
            q = cand
            for i in range(n-1,t-1,-1):
                w = 1 << i
                q = (q | (q >> w)) & ((1 << w)-1)
            if q&1 or q >> ((1<<t)-1):
                return
            if any((q & u)==q for u in inc):
                options.add(q)
    add(0, full)
    return antichain(options)

def side(g,i):
    adj = list(bits(g[i]))
    t=len(adj)
    order = adj + [a for a in range(len(g)) if a != i and a not in adj]
    h=tuple(sum(1 << j for j,b in enumerate(order) if g[a]>>b&1) for a in order)
    return restricted(h,t)

def profile_file(n):
    return Path(__file__).resolve().parent/('links%d.json'%n)

def classes(n):
    path=profile_file(n)
    if path.exists():
        return [tuple(g) for g in json.loads(path.read_text())]
    gs=[g for g in graphs(n) if min(map(int.bit_count,g))>=2 and bad(g)]
    path.write_text(json.dumps(gs))
    return gs

def stats(n):
    types=Counter()
    good=[]
    for g in classes(n):
        profile = [side(g,i) for i in range(n)]
        if all(profile):
            good.append(g)
            types[sum(map(int.bit_count,g))//2]+=1
        if n==8:
            print('degrees', ''.join(str(x.bit_count()) for x in g),'choices',[[p.bit_count() for p in s] for s in profile])
    print(n,len(classes(n)),len(good), types)
    return good

if __name__ == '__main__':
    for a in sys.argv[1:] or ['8','9']:
        stats(int(a))

