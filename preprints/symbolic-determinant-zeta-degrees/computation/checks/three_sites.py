"""Finite checks of the integral three-site restrictions. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb
from pathlib import Path
from random import Random
import sys


def shell(m, w, u, k):
    letters = [tuple(a.count(i) for i in range(w))
               for a in combinations_with_replacement(range(w), u)]
    assert len(letters) == comb(w+u-1, u)
    assert 1 <= 2*u <= m
    by_norm = defaultdict(list)
    for word in product(letters, repeat=k):
        x = sum(word, ())
        by_norm[sum(t*t for t in x)].append(x)
    group = max(by_norm.values(), key=len)
    assert len(group)*(k*u*u+1) >= len(letters)**k
    outputs = {tuple(2*a for a in x): x for x in group}
    for x, y in product(group, repeat=2):
        z = tuple(a+b for a, b in zip(x, y))
        assert (z in outputs) == (x == y)
    return dict(m=m, w=w, u=u, k=k, retained=len(group), total=len(letters)**k)


def apfree(M):
    # A simple progression-free set suffices for checking the finite selection.
    S = set()
    for t in range(M//2):
        z = t
        while z and z % 3 != 2:
            z //= 3
        if not z:
            S.add(t)
    assert all((x+y)*pow(2, -1, M)%M not in S or x == y
               for x, y in product(S, repeat=2))
    return S


def triples(m, t, k):
    assert 0 < 3*t <= m
    universe = set(range(m))
    part = []
    for x in combinations(range(m), t):
        for y in combinations(sorted(universe-set(x)), t):
            z = tuple(sorted(universe-set(x)-set(y)))
            part.append((x,y,z))
    out = []
    for word in product(part, repeat=k):
        out.append(tuple(tuple(i*m+j for i, block in enumerate(word)
                               for j in block[pos]) for pos in range(3)))
    return out


def select(m, t, k):
    E = triples(m,t,k)
    R, D = comb(m, t), comb(m-t, t)
    assert len(E) == (R*D)**k
    assert [max(Counter(e[i] for e in E).values()) for i in range(3)] == [
        D**k, D**k, comb(2*t, t)**k]
    M = 6*D**k+1
    S = apfree(M)
    inv = pow(2, -1, M)
    rng = Random(10000*m+100*t+k)

    def trial(X, alpha, beta):
        # Evaluation on every incident word. Occupied vertices may be
        # restricted only after checking all surviving edges.
        all_x = sum(X)
        h1, h2, h3 = {}, {}, {}
        good = []
        occ = Counter()
        for a, b, c in E:
            if a not in h1:
                h1[a] = (alpha+sum(X[i] for i in a)) % M
            if b not in h2:
                h2[b] = (beta+sum(X[i] for i in b)) % M
            if c not in h3:
                h3[c] = (alpha+beta+all_x-sum(X[i] for i in c))*inv % M
            if h1[a] in S and h2[b] in S and h3[c] in S:
                assert h1[a] == h2[b] == h3[c]
                good.append((a,b,c))
                occ.update(enumerate((a,b,c)))
        isolated = [e for e in good if all(occ[v] == 1 for v in enumerate(e))]
        cols = [set(e[i] for e in isolated) for i in range(3)]
        assert all(len(z) == len(isolated) for z in cols)
        assert [e for e in E if all(v in cols[i] for i,v in enumerate(e))] == isolated
        return len(good), len(isolated)

    if (m,t,k) == (3,1,1):
        # Exhaust the hash law up to a simultaneous translation of all
        # weights, absorbed by shifting the two independent labels.
        stats = Counter(trial((0,i,j),a,b)
                        for i,j,a,b in product(range(M), repeat=4))
        N = M**4
        assert sum(x*f for (x,y),f in stats.items())*M*M == N*len(E)*len(S)
        assert sum(y*f for (x,y),f in stats.items())*2*M*M >= N*len(E)*len(S)
        label = "exact"
    else:
        N = 120
        stats = Counter(trial([rng.randrange(M) for _ in range(m*k)],
                              rng.randrange(M), rng.randrange(M)) for _ in range(N))
        label = "sample"
    return dict(m=m, t=t, k=k, modulus=M, law=label, trials=N,
                best=max(y for x,y in stats), edges=len(E))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = {"multiplication": [shell(*v) for v in
                              [(2,2,1,8), (3,4,1,4), (4,3,2,3), (5,4,2,3), (6,3,3,3)]],
            "permutation": [select(*v) for v in
                            [(3,1,1), (3,1,2), (3,1,4), (4,1,3), (6,2,1), (6,2,2)]]}
    for tag, rows in data.items():
        print(tag, [(r["m"],r["k"],r.get("best", r.get("retained"))) for r in rows])
    if "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_bytes((json.dumps(data, indent=2)+"\n").encode())
