"""Small exact tests of the line optimization and local packing formulas.
Only the Python standard library is used. Run with assertions enabled.
"""
from fractions import Fraction
from itertools import product
from math import ceil

def line(m, r):
    # Verify all integer extreme-point candidates without using the separator bound.
    n = 2*m
    opt = Fraction(-m)
    count = 0
    for ell in range(1, ceil(m/r)+1):
        word = [0]  # rotate a minimum into the first position
        def extend():
            nonlocal opt, count
            j = len(word)
            if j == n:
                if max(word) != ell:
                    return
                count += 1
                raw = sum(abs(word[i]-word[i+m]) for i in range(m))
                opt = max(opt, Fraction(raw-m,ell))
                return
            neighbors = [word[i] for i in range(j) if min(j-i,n+i-j) <= r]
            for z in range(max(0,max(neighbors)-1), min(ell,min(neighbors)+1)+1):
                word.append(z)
                extend()
                word.pop()
        extend()
    closed = max(m-Fraction(m+r*(i*i//2),i) for i in range(1,ceil(m/r)+1))
    assert opt == closed, (m,r,opt,closed)
    return count

def line_witness(m,r):
    n = 2*m
    for ell in range(1, ceil(m/r)+1):
        half = [0]*(m-r*(ell-1)) + [h for h in range(1,ell) for _ in range(r)]
        a = half + [ell-h for h in half]
        assert len(a)==n and min(a)==0 and max(a)==ell
        assert max(abs(a[i]-a[(i+z)%n]) for z in range(1,r+1) for i in range(n))==1
        assert sum(abs(a[i]-a[i+m]) for i in range(m))==m*ell-r*(ell*ell//2)

def packing(n,h,f):
    # A nonzero entry is represented by its integral exponent in base 2.
    # The four local arrays are formed separately, then contracted explicitly.
    # The exponent of the scalar 1/2 is included at vertex 2.
    d = 2*(n-h)
    p = n+d
    alphabet = 1<<n
    wide,narrow = 1<<(n-h),1<<h
    suffix = 1<<(d-f)
    b = p*(suffix-1)
    grid = 1<<(b+1)
    out = {}
    for prefix in range(1<<f):
        table = [{(i,j):[] for i in range(wide) for j in range(narrow)} for _ in range(4)]
        for vertex in range(4):
            for x in range(alphabet):
                if vertex % 2 == 0:
                    word = (x % (1<<(n-2*h))) << n
                    mask = ((1<<(n-2*h))-1)<<n
                else:
                    word = x
                    mask = alphabet-1
                if word//suffix != (prefix & (mask//suffix)):
                    continue
                e = p*(word%suffix)
                if vertex >= 2:
                    e = -e - int(vertex==2)
                assert e <= b
                for i in range(wide):
                    for j in range(narrow):
                        if vertex==0:
                            use = i==x>>(n-h) and j==(x>>(n-2*h))%narrow
                        elif vertex==2:
                            use = j==x>>(n-h) and i==(x>>(n-2*h))%narrow
                        else:
                            use = i==j
                        if use:
                            table[vertex][i,j].append((x,e))
        for a,c,bb,dd in product(range(wide),range(wide),range(narrow),range(narrow)):
            for t in product(table[0][a,dd],table[1][a,bb],table[2][c,bb],table[3][c,dd]):
                labels, exps = zip(*t)
                power = b+1+sum(exps)
                assert power>=0
                out[labels] = out.get(labels,0)+(1<<power)
    for x in product(range(alphabet),repeat=4):
        target = grid//2 if x[:2]==x[2:] else 0
        value = out.get(x,0)
        residue = (target-value)%grid
        assert (min(residue,grid-residue)<<p)<=grid
        if f==d:
            assert value==target
    return alphabet**4

def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    linecases = [(m,r) for m in range(2,7) for r in range(1,m+1)]
    print("line optima:",len(linecases),"extremal candidates:",sum(line(*a) for a in linecases))
    for m in range(2,45):
        for r in range(1,m+1):
            line_witness(m,r)
    print("line witnesses: all 2 <= m <= 44, 1 <= r <= m, every permitted layer count")
    params = [(n,h,f) for n in range(1,5) for h in range(0,n//2+1) for f in range(2*(n-h)+1)]
    print("four-site packings:",len(params),"output entries:",sum(packing(*a) for a in params))
    print("all exact tests passed")

if __name__=='__main__':
    main()
