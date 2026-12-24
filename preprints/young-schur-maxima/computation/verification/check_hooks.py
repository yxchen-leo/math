"""Check the shifted product and all hook endpoints with integer arithmetic."""
from math import factorial, prod
from collections import Counter
from itertools import combinations
from sys import argv

def strict_parts(n, cap):
    if n == 0:
        yield ()
    for v in range(min(n,cap),0,-1):
        for tail in strict_parts(n-v,v-1):
            yield (v,)+tail

def dimension(s):
    p = prod((a-b) for a,b in combinations(s,2))
    q = prod((a+b) for a,b in combinations(s,2))*prod(map(factorial,s))
    g,r = divmod(factorial(sum(s))*p,q)
    assert r == 0
    return g

def doubled(s):
    # Fill the diagonal hooks separately. Arm length a, leg length a-1.
    boxes = set()
    for i,a in enumerate(s):
        boxes.update((i,i+j) for j in range(a+1))
        boxes.update((i+j,i) for j in range(1,a))
    rows = Counter(i for i,j in boxes)
    cols = Counter(j for i,j in boxes)
    assert all((i,j) in boxes for i,r in rows.items() for j in range(r))
    assert all((i,j) in boxes for j,c in cols.items() for i in range(c))
    return [rows[i]+cols[j]-i-j-1 for i,j in boxes]

def by_word(s):
    # u has minus steps j if j+1 belongs to s.
    # Read u backwards on the left, reverse signs, insert +, copy u.
    d = {a-1 for a in s}
    half = [-1 if j in d else 1 for j in range(max(s,default=0))]
    word = [-x for x in reversed(half)]+[1]+half
    return [j-i for i,x in enumerate(word) for j,y in enumerate(word)
            if i<j and x==1 and y==-1]

def check(nmax):
    total=0
    for n in range(nmax+1):
        shifted=0
        for s in strict_parts(n,n):
            total+=1
            g=dimension(s)
            hooks=doubled(s)
            assert len(hooks)==2*n
            assert sorted(hooks)==sorted(by_word(s))
            h=prod(hooks)
            assert h*g*g==2**len(s)*factorial(n)**2
            shifted+=2**(n-len(s))*g*g
        assert shifted==factorial(n)
    print(f"PASS n=0..{nmax}, {total} strict partitions")
    print("Checked hook multiset, size, exact doubling, integrality and shifted Plancherel sum.")
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(int(argv[1]) if len(argv)>1 else 45)
