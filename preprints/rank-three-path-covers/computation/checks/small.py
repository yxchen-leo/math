"""Exact small-instance tests for the two estimates in the proof of R2.H3."""
from itertools import combinations_with_replacement
from functools import cache


def bits(A):
    while A:
        a = A & -A
        yield a
        A ^= a


def submasks(A):
    t = A
    while True:
        yield t
        if not t:
            break
        t = (t-1) & A


def verify(n, labels):
    X = (1<<n)-1
    names = dict(enumerate(labels))

    @cache
    def paths(first, A, B):
        yield_from = [(first, first, 0)]
        for j,ell in names.items():
            c = 1<<j
            if c & B and first & ell:
                for b in bits(ell & A):
                    for last, V, L in paths(b, A ^ b, B ^ c):
                        yield_from.append((last, V|first, L|c))
        return set(yield_from)

    @cache
    def pack(A,B):
        # (number of paths, tips, isolated points)
        if not A:
            return {(0,0,0)}
        first = A & -A
        sols = set()
        for start in bits(A):
            for last, V, L in paths(start,A ^ start,B):
                if not (V&first) or last < start:
                    continue
                for k,T,I in pack(A^V,B^L):
                    sols.add((k+1,T|start|last,I|(start if start==last else 0)))
        return sols
    sols = pack(X,(1<<len(labels))-1)
    best = min((k,-t.bit_count()) for k,t,i in sols)
    k = best[0]
    sets = {}
    for j,t,i in sols:
        if (j,-t.bit_count()) == best:
            sets[t] = sets.get(t,0) | i
    def f(t):
        return sum((e&t).bit_count()>=2 for e in labels)
    for t,r in sets.items():
        h = sum((e&t).bit_count()>=2 and (e&r)!=0 for e in labels)
        if 2*k+2*h > t.bit_count()+r.bit_count():
            raise ValueError(('R',labels,k,t,r,h))
        for u in submasks(t):
            pairs = {e&u for e in labels if (e&u).bit_count()==2}
            triples = sum((e&u).bit_count()==3 for e in labels)
            if len(pairs)+2*triples>u.bit_count():
                raise ValueError(('sparsity',labels,t,u))
            if u&r==0 and f(u|r)>f(u)+h:
                raise ValueError(('score',labels,t,r,u))
    paths.cache_clear()
    pack.cache_clear()
    return len(sets)


if __name__=='__main__':
    instances = tested = 0
    for n in range(5):
        labels = [z for z in range(1<<n) if z.bit_count() in [2,3]]
        for b in range(6):
            for family in combinations_with_replacement(labels,b):
                tested += verify(n,family)
                instances += 1
    print(instances, 'families and', tested, 'optimal endpoint sets')
