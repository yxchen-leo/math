"""Finite checks in the proof of the small-gcd prefix counting theorem.
All numbers are exact. Run with assertions enabled, from this directory.
"""
from math import gcd
from low_alphabet import triples

T = {'A':(1,1,2), 'B':(1,3,2), 'C':(3,1,2), 'D':(3,3,2), 'E':(2,)}
G = {s:[(next(h for h in T if T[h] == w),(x,y)) for x,y,w in out]
     for s,out in triples().items()}


def inv(w,x,y):
    for c in reversed(w):
        for g in reversed(T[c]):
            x,y = g*y-x,x
    return x,y


def matrix(w):
    return inv(w,1,0),inv(w,0,1)  # columns


def det(x,y):
    return x[0]*y[1]-x[1]*y[0]


def possible(A,B):
    k,l = abs(det(*A)),abs(det(*B))
    if any(gcd(*a,*b,k*l) > 1 for a,b in (A,B)):
        return False
    # If a primitive v belongs to both lattices, supplement v to a
    # unimodular basis. Every column has second coordinate divisible by
    # the relevant determinant, so every mixed minor is 0 mod gcd(k,l).
    return all(det(a,b) % gcd(k,l) == 0 for a in A for b in B)


def advance(S):
    D = {}
    for u,j in S:
        for h,v in G[u]:
            D.setdefault(h,set()).add((v,j))
        if j and u != (0,0):
            a,b = u
            D.setdefault('E',set()).add(((b,(2+2*(a+b))%3),False))
    return D


def separate(S,n):
    pairs = [('',S,'',S)]
    counts = []
    for i in range(n):
        pairs = [(a+h,v,b+k,z) for a,s,b,t in pairs
                 for h,v in advance(s).items() for k,z in advance(t).items()
                 if (i or h < k) and possible(matrix(a+h),matrix(b+k))]
        counts.append(len(pairs))
    print('pairs', sorted(S), counts)
    assert not pairs


def rank_one(roots):
    # Closure over states and products modulo 3. Empty words use I.
    I = ((1,0),(0,1))
    q = [(S,I) for S in roots]
    seen = set()
    while q:
        S,M = q.pop()
        if (S,M) in seen:
            continue
        seen.add((S,M))
        for h,L in advance({S}).items():
            (a,b),(c,d) = M
            N = tuple(((a*x+c*y)%3,(b*x+d*y)%3) for x,y in matrix(h))
            assert N != ((0,0),(0,0))
            q.extend((R,N) for R in L)
    print('nonzero products mod 3, reachable states', len(seen))


def main():
    B = {(1,1),(2,0)}
    C = {(0,0),(2,2)}
    rank_one([(u,False) for u in G] + [(u,True) for u in B])
    separate({(u,True) for u in B},20)
    separate({(u,False) for u in C},12)
    # A prefix from a *fixed* start without an E is either deterministic
    # or has possible next states contained in B or C.
    todo = [frozenset([u]) for u in G]
    sets = set()
    while todo:
        U = todo.pop()
        if U in sets:
            continue
        sets.add(U)
        assert len(U) == 1 or U <= B or U <= C
        todo.extend(frozenset(v for v,j in V)
                    for V in advance({(u,False) for u in U}).values())
    print('ordinary subsets',len(sets))
    for w,a in [('AA',2),('AB',2),('BA',0),('BB',0),('BEE',6),('ABA',2),('ABB',2)]:
        x,y = inv(w,1,0)
        assert x%2 and y*pow(x,-1,2**len(w)) % 2**len(w) == a
    for h in T:
        (x,y),(u,v) = matrix(h)
        assert (x%2,y%2,u%2,v%2) == (1,int(h=='E'),0,0)
    assert (1,1) in G and G[1,1] == [('A',(2,0))]
    assert not advance({((0,0),True)}).get('E')
    # B-B and B-BA sequence weights at z=192^(1/18).
    # z^3=192^(1/6)<5/2, z^3/6 + z^6/12 < 1.
    assert 192*2**6 < 5**6 and 5*4 + 25 < 48
    print('CHECKED')


if __name__ == '__main__':
    main()
