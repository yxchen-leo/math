"""Filter links by the necessity of every selected triangle.
Fix an omitted selected triangle on v,a,b in a minimal bad family.
Color all other edges as in a splitting of that family without vab.
With colours off the star of v fixed, every solution on that star for
the remaining rows forces va,vb to equal the colour of ab.
"""
from stars import *

@lru_cache(None)
def star_assignments(n):
    return [(1 << (1<<n)) - 1] + [sum(1 << m for m in range(1 << n) if m >> i & 1) for i in range(n)]


def valid_roots(g):
    n=len(g)
    full,*mask = star_assignments(n)
    edges = [(i,j) for i in range(n) for j in bits(g[i]) if i<j]
    forbid = [(mask[i]&mask[j], full ^ (mask[i]|mask[j])) for i,j in edges]
    def essential(k):
        target = forbid[k][0]
        rows = forbid[:k]+forbid[k+1:]
        def rec(i,c):
            if not c & target:
                return False
            if i==len(rows):
                return not c & ~target
            a,b=rows[i]
            return rec(i+1,c & ~a) or rec(i+1,c & ~b)
        return rec(0,full)
    return [edge for k,edge in enumerate(edges) if not essential(k)]

def admissible(n):
    return [g for g in classes(n) if not valid_roots(g)]

if __name__ == '__main__':
    for a in sys.argv[1:] or ['8','9']:
        n=int(a)
        gs=classes(n)
        ok=[]
        for g in gs:
            bads=valid_roots(g)
            if not bads: ok.append(g)
            if n==8:print(''.join(str(x.bit_count()) for x in g),bads)
        print(n,len(gs),len(ok),Counter(sum(map(int.bit_count,g))//2 for g in ok))

