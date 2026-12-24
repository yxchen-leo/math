"""Check triangular matrix identities and exact integer counts in Part VI.

Python 3.10+, standard library only.  A monomial is stored as an exponent
tuple. The tests work over Z and use no random substitutions.
"""
from collections import Counter
from decimal import Decimal, localcontext
from itertools import product
from math import comb, prod
from pathlib import Path
import argparse


def width(s):
    # Compute each rank separately. Check against a symmetric chain count
    # where a closed expression is available.
    a = [1]
    for t in s:
        b = [0]*(len(a)+t)
        for j, v in enumerate(a):
            for i in range(j, j+t+1):
                b[i] += v
        a = b
    assert a == a[::-1] and max(a) == a[sum(s)//2]
    if len(s) == 2:
        assert max(a) == min(s)+1
    return max(a)


def check_product(b, step, mult, expand):
    # c[exponent] = multiplicity, exponents are expressed in units y_i.
    labels, used = [], []
    for B, c in zip(b, mult):
        blocks = []
        high = 0
        for s in range(B+1):
            for serial in range(c.get(B-s, 0)):
                # Index 0 uses an entry of exponent B-s. Index k in
                # [1,s] uses a fresh copy of exponent B+1.
                slots = [(B-s, serial)] + [(B+1, high+k) for k in range(s)]
                high += s
                blocks.append((s, slots))
        assert high <= c.get(B+1, 0)
        taken = [t for _, slots in blocks for t in slots]
        assert len(set(taken)) == len(taken)
        assert all(0 <= k < c[a] for a,k in taken)
        labels.append(blocks)
        used.append(len(taken))
    capacity = 0
    positions = set()
    for chosen in product(*labels):
        s, slots = zip(*chosen)
        row = [u for u in product(*(range(t+1) for t in s))
               if sum(u) == sum(s)//2]
        assert width(s) == len(row)
        capacity += len(row)
        if not expand:
            continue
        # Distinct blocks have disjoint sets of input positions, so it
        # suffices to calculate their matrix entries separately.
        M = Counter()
        for label in product(*(range(t+1) for t in s)):
            source = tuple(pool[k] for pool, k in zip(slots, label))
            assert source not in positions
            positions.add(source)
            for i, u in enumerate(row):
                if any(k and x != k for k,x in zip(label,u)):
                    continue
                left = tuple(0 if k else x for k,x in zip(label,u))
                for j, v in enumerate(row):
                    if any(k and y >= k for k,y in zip(label,v)):
                        continue
                    right = tuple(k-1-y if k else t-y
                                  for k,t,y in zip(label,s,v))
                    assert min(right) >= 0
                    z = tuple(h*(x+a+y) for x,(a,_),y,h in
                              zip(left,source,right,step))
                    M[i,j,z] += (-1)**sum(bool(k) for k in label)
        target = tuple(x*y for x,y in zip(step,b))
        assert {k:v for k,v in M.items() if v} == {
            (j,j,target):1 for j in range(len(row))}
    assert not expand or len(positions) == prod(used)
    return capacity, prod(used)


def binomial(n,q):
    return {j:comb(2*n,j)*q**j for j in range(2*n+1)}


def gaps(n):
    k,odd = divmod(n,2)
    step = 1 if odd else 2
    c = {(2*j)//step:comb(n,j)*4**j for j in range(n+1)}
    return n//step, step, c


def cap2(n):
    k,odd = divmod(n,2)
    a = total = 0
    t = 1
    for i in range(k+1):
        a += t
        total += a*a
        if i < k:
            t, rem = divmod(t*4*(n-i), i+1)
            assert rem == 0
    assert t == comb(n,k)*4**k
    return (2 if odd else 1)*total, a*a


def one_step(c,b):
    need = sum(s*c.get(b-s,0) for s in range(1,b+1))
    available = c.get(b+1,0)
    assert 0 < need <= available
    return need, available


def run():
    print("explicit products, all input labels and all output entries")
    for d,q,n in [(1,2,3),(2,2,1),(2,2,2),(2,2,3),(2,3,2),
                  (3,2,1),(3,2,2),(3,3,1),(4,2,1),(5,2,1),(6,2,1)]:
        c = binomial(n,q)
        h,t = check_product([n]*d,[1]*d,[c]*d,True)
        u = sum(c[i] for i in range(n+1))
        need,_ = one_step(c,n)
        assert t == (u+need)**d
        print(f"d={d} q={q} n={n}: output={h}, allocated={t}")
    for n in range(1,6):
        b,e,c = gaps(n)
        h,t = check_product([b]*2,[e]*2,[c]*2,True)
        assert h == cap2(n)[0]
        print(f"even exponents, n={n}: output={h}, allocated={t}")
    h,t = check_product([2,3,1],[1,2,3],
        [{0:1,1:1,2:1,3:3},{0:1,2:1,3:2,4:4},{0:1,2:1}],True)
    print("unequal exponents and strides",h,t)
    count = 0
    for n in range(1,101):
        b,e,c = gaps(n)
        need,available=one_step(c,b)
        assert (9*need <= 5*available if n%2 else 9*need <= available)
        count += 1
        for q in range(2,22):
            need,available=one_step(binomial(n,q),n)
            assert (q-1)**2*need <= available
            count += 1
    print(count,"one-coordinate supply inequalities checked")
    lines = ["n\tcopies\tmatching_copies\tunrounded_cost_over_n\tunrounded_cost_over_unrounded_matching"]
    with localcontext() as ctx:
        ctx.prec = 32
        for n in list(range(1,21))+[50,51,100,101,500,501,1000,1001,5000,5001]:
            h,m = cap2(n)
            u = 16**n
            r,z = (u+h-1)//h, (u+m-1)//m
            assert (r-1)*h < u <= r*h and (z-1)*m < u <= z*m
            assert h>=m
            lines.append(f"{n}\t{r}\t{z}\t{Decimal(u)/(h*n):.12f}\t{Decimal(m)/h:.12f}")
            if n>=5000:
                print(lines[-1])
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: checks use assert.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate the reference table")
    args = parser.parse_args()
    content = run()
    path = Path(__file__).with_name("parity.tsv")
    if args.write:
        path.write_bytes(content.encode("ascii"))
    assert path.read_text(encoding="ascii")==content
