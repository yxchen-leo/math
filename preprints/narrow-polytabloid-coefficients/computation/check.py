"""Exact verification of the potential inequalities and the transpose signs, Python 3.10+."""
from functools import lru_cache
from math import lcm
from collections import Counter

@lru_cache(None)
def words(shape):
    if not sum(shape):
        return ((),)
    return tuple(
        v + (i,) for i,m in enumerate(shape)
        if m and (i+1 == len(shape) or shape[i+1] < m)
        for v in words(shape[:i]+(m-1,)+shape[i+1:])
    )

def columns(w):
    used = Counter()
    blocks = [[] for _ in range(w.count(0))]
    for t,i in enumerate(w):
        blocks[used[i]].append(t)
        used[i] += 1
    return blocks

def transpose(w):
    seen, result = Counter(), []
    for i in w:
        result.append(seen[i])
        seen[i]+=1
    return tuple(result)

def eps(w):
    return (-1)**sum(row>v for j,v in enumerate(w) for row in w[:j])

def pair(S,U):
    parity = 0
    for col in columns(U):
        perm = [S[t] for t in col]
        if sorted(perm) != list(range(len(col))):
            return 0
        parity += sum(x>y for j,y in enumerate(perm) for x in perm[:j])
    return (-1)**parity

def path(w):
    h = 0
    for x in w:
        h += 1-2*x
        yield h

def check(n):
    unit = lcm(*range(1,n+1))
    H = [0]
    for i in range(1,n+1):
        H.append(H[-1]+unit//i)
    def phi(w):
        return sum(H[h] for h in path(w))
    diag = off = high = 0
    for k in range(n//2+1):
        family = words((n-k,k))
        rank = {w:i for i,w in enumerate(family)}
        inverse = []
        for i,u in enumerate(family):
            sums = Counter({i:1})
            for a,b in columns(u)[:k]:
                assert max(tuple(path(u))[a:b]) <= b-a
            for mask in range(1<<k):
                s = list(u)
                for j,(a,b) in enumerate(columns(u)[:k]):
                    if (mask>>j)&1:
                        s[a],s[b]=1,0
                s = tuple(s)
                if s not in rank:
                    continue
                j = rank[s]
                flips = mask.bit_count()
                assert phi(u)-phi(s) >= 2*flips*unit
                assert pair(s,u) == (-1)**flips
                if k<=4 or n<=10:
                    assert pair(transpose(u),transpose(s)) == eps(u)*eps(s)*pair(s,u)
                if not flips:
                    diag += 1
                    assert i==j
                else:
                    off += 1
                    for p,v in inverse[j].items():
                        sums[p] -= (-1)**flips*v
            sums = {p:v for p,v in sums.items() if v}
            assert sum(abs(v) for v in sums.values()) <= 2*n**(phi(u)//(2*unit))
            high = max(high,max(map(abs,sums.values())))
            inverse.append(sums)
    return diag,off,high

if __name__ == "__main__":
    print("n  standard tableaux  non-diagonal entries  max absolute inverse entry")
    for size in range(2,15):
        print(size, *check(size))
