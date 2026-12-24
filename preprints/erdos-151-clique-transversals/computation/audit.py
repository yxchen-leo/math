"""Second, independent verification of the two finite local claims for H=13.
Only Python's standard library. No dependence on links.py, slack.py or cross.py.
Do not run with python -O.
"""
from itertools import combinations as choose, combinations_with_replacement, product
from collections import Counter

def by_rows(n, top, triangles_allowed):
    """Enumerate adjacency matrices row by row.

    We may sort the degrees increasingly. Among all such orderings choose
    one maximizing the upper triangle read in row order. If i<j have the
    same degree, their columns, restricted to rows <i, must then be
    lexicographically nonincreasing, since we can interchange i,j.
    No uniqueness of representatives is required.
    """
    N = [set() for _ in range(n)]
    def step(i):
        if i == n:
            yield tuple(frozenset(s) for s in N)
            return
        left = len(N[i])
        low = max(left, len(N[i-1]) if i else 0)
        for d in range(low, min(top,left+n-1-i)+1):
            if i and len(N[i-1]) == d:
                a = tuple(j in N[i-1] for j in range(i-1))
                b = tuple(j in N[i] for j in range(i-1))
                if a < b:
                    continue
            eligible = [j for j in range(i+1,n) if len(N[j]) < top and
                        (triangles_allowed or N[i].isdisjoint(N[j]))]
            for T in choose(eligible, d-left):
                for j in T:
                    N[i].add(j)
                    N[j].add(i)
                yield from step(i+1)
                for j in T:
                    N[i].remove(j)
                    N[j].remove(i)
    yield from step(0)

def link_bad(N):
    """Search edge colours by an uncovered spoke colouring.
    A row is an assignment to the spokes. Each edge colour rules out the
    rows with both endpoints in that colour. To cover any particular row
    some still unassigned edge monochromatic in the row must be used.
    """
    n = len(N)
    E = [(a,b) for a in range(n) for b in N[a] if a<b]
    options = []
    for c in product([0,1],repeat=n):
        o = [(j,c[a]) for j,(a,b) in enumerate(E) if c[a]==c[b]]
        if len(o)==0:
            return False
        options.append(o)
    fixed = {}
    def dfs():
        shortest = None
        for row in options:
            if any(fixed.get(e)==b for e,b in row):
                continue
            free = [(e,b) for e,b in row if e not in fixed]
            if not free:
                return False
            if shortest is None or len(free)<len(shortest):
                shortest=free
        if shortest is None:
            return True
        for e,b in shortest:
            fixed[e]=b
            if dfs():
                return True
            del fixed[e]
        return False
    return dfs()

def audit_links():
    for n in (7,8):
        count = Counter()
        for G in by_rows(n,n-1,False):
            if not link_bad(G):
                continue
            assert n==8
            deg = tuple(map(len,G))
            count[deg]+=1
            assert sum(deg)<=24
            if sum(deg)==24 and deg!=(3,)*8:
                assert 2 in deg
                assert all(deg[y]==4 for x in range(n) if deg[x]==2 for y in G[x])
                assert all(deg[y]!=4 for x in range(n) if deg[x]==4 for y in G[x])
        print("link roots",n,"surviving degree patterns",sorted(count))

def residual_ok(G):
    """Any K4 is excluded. Every four-set must contain an induced-graph
    maximal edge or a triangle. Ambient maximal edges remain maximal."""
    for T in choose(range(len(G)),4):
        ed=[(x,y) for x,y in choose(T,2) if y in G[x]]
        if len(ed)==6:
            return False
        if not any((not (G[x] & G[y])) or (G[x] & G[y]).intersection(T) for x,y in ed):
            return False
    return True

def family(G):
    """The masks give the bare neighbours in R of each of four exposed
    vertices. Test the neighbourhood inequalities for every independent I.
    """
    n=len(G)
    I=[frozenset(T) for k in range(1,4) for T in choose(range(n),k)
       if all(j not in G[i] for i,j in choose(T,2))]
    assert not any(all(j not in G[i] for i,j in choose(T,2)) for T in choose(range(n),4))
    V=frozenset(range(n))
    choices=I+[frozenset()]
    result=[]
    for F in combinations_with_replacement(choices,4):
        if sum(map(len,F))<2*n-4:
            continue
        if frozenset.union(*F)!=V:
            continue
        if all(sum(bool(A & J) for A in F)>=len(J) for J in I):
            result.append(F)
    return I,result

def possible_pair(A,B,I):
    """Try disjoint groups and each possible identification of one slot.
    Every cross-pair with intersecting masks is forced nonadjacent.
    """
    for pair in [None]+[(i,j) for i in range(4) for j in range(4) if A[i]==B[j]]:
        valid = True
        for J in [frozenset()]+I:
            P=[i for i in range(4) if not A[i]&J]
            Q=[j for j in range(4) if not B[j]&J]
            for k in range(len(P)+1):
                if k+len(Q)+len(J)<6:
                    continue
                for M in choose(P,k):
                    # For this selection from the first group, take every
                    # compatible vertex from the second, but count once.
                    L=[j for j in Q if all((i,j)==pair or A[i]&B[j] for i in M)]
                    dup = int(pair is not None and pair[0] in M and pair[1] in L)
                    if k+len(L)-dup+len(J)>=6:
                        valid=False
                        break
                if not valid:
                    break
            if not valid:
                break
        if valid:
            return True
    return False

def audit_residual(n):
    C=Counter()
    bound=1 if n==8 else 4
    # Reuse certified cases on isomorphism only by finding an actual
    # labelled bijection. The row generation itself is exhaustive.
    from itertools import permutations
    seen={}
    def key(G):
        d=tuple(map(len,G))
        code=tuple(sum(1<<v for v in N) for N in G)
        if code in seen: return seen[code]
        return None
    def mark(G,res):
        d=tuple(map(len,G))
        blocks=[[i for i,di in enumerate(d) if di==k] for k in sorted(set(d))]
        for P in product(*(permutations(B) for B in blocks)):
            p=sum(P,())
            K=tuple(sum(1<<j for j,v in enumerate(p) if v in G[i]) for i in p)
            seen[K]=res
    reps=0
    for G in by_rows(n,3,True):
        if not residual_ok(G): continue
        found=key(G)
        if found is not None:
            C[found]+=1
            continue
        reps+=1
        I,F=family(G)
        E=[set() for a in F]
        for i,a in enumerate(F):
            assert not possible_pair(a,a,I)
            for j,b in enumerate(F[:i]):
                if possible_pair(a,b,I):
                    E[i].add(j)
                    E[j].add(i)
        def clique(candidates,k):
            if k==0: return True
            pool=set(candidates)
            while len(pool)>=k:
                a=pool.pop()
                if clique(pool&E[a],k-1):return True
            return False
        q=0
        while clique(range(len(F)),q+1):
            q+=1
            assert q<=bound
        result=(len(F),q)
        C[result]+=1
        mark(G,result)
    print("unused",n,"classes",reps,"(patterns, clique)",sorted(C))
    assert reps==(3 if n==8 else 10)

if __name__=='__main__':
    assert __debug__
    audit_links()
    for n in (8,7):audit_residual(n)
    print("all finite checks passed")

