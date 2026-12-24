"""Independent checks for the finite examples from construct.py.

The cyclotomic verification uses ordinary cyclic convolution instead of
period multiplication.  Root counts use signed primitive remainders
instead of Descartes' rule.  All operations are exact.
"""
from collections import Counter
from hashlib import sha256
from math import gcd
import argparse
import json
import construct

if not __debug__:
    raise RuntimeError("Do not use -O.")


def primitive(p):
    while p and p[-1] == 0:
        p.pop()
    if p:
        a = gcd(*p)
        return [v//a for v in p]
    return []


def remainder(p, q):
    # Reduce with a positive multiplier at every step, preserving signs.
    while len(p) >= len(q):
        d, t = len(p)-len(q), p[-1] * (1 if q[-1] > 0 else -1)
        h = [abs(q[-1])*u for u in p]
        for i, u in enumerate(q):
            h[d+i] -= t*u
        p = primitive(h)
    return p


def root_counts(f):
    p, q = list(f), primitive([i*t for i,t in enumerate(f) if i])
    assert p[0]
    signs = [[-1 if row[-1]<0 else 1, row[0], (-1)**(len(row)-1)*row[-1]]
             for row in (p, q)]
    while len(q)>1:
        p, q = q, [-t for t in remainder(p, q)]
        assert q, "the polynomial must have simple roots"
        signs.append([q[-1], q[0], (-1)**(len(q)-1)*q[-1]])

    def variation(seq):
        last = 0
        total = 0
        for t in seq:
            if t:
                total += (last*t < 0)
                last = t
        return total
    plus, zero, minus = map(variation, zip(*signs))
    return minus-zero, zero-plus


def verify_period(res):
    ell, a, k = res["conductor"], res["primitive_root"], res["blocks"]
    assert ell > 2 and all(ell % j for j in range(2,ell))
    assert (ell-1) % (2*k) == 0
    powers = [pow(a, j, ell) for j in range(ell-1)]
    assert sorted(powers) == list(range(1,ell))
    coeff = res.get("beta", (1,)+(0,)*(k-1))
    x = [0]*ell
    u = [0]*ell
    for j, i in enumerate(powers):
        x[i] = coeff[j%k]
        u[i] = int(j%k == 0)
    assert len({tuple(x[i] for i in powers[j:]+powers[:j])
                for j in range(ell-1)}) == k

    def prod(s,t):
        out = [0]*ell
        for i,b in enumerate(s):
            if b:
                for j,c in enumerate(t):
                    out[(i+j)%ell] += b*c
        return out

    P = res["period_polynomial"]
    assert len(P) == k+1 and P[-1] == 1
    v = [0]*ell
    for t in P[::-1]:
        v = prod(v, x)
        v[0] += t
    # A polynomial of degree at most ell-1 vanishes at a primitive
    # ellth root iff all coefficients agree.
    assert len(set(v)) == 1
    b = res['block_size']
    if b == 1:
        return
    M = res["modulus"]
    assert res["r"]%M == res["D"]%M == 1 and res["A"]%M == 0
    if b == 4:
        assert M == 75 and ell not in (3,5)
        assert all((t+5)%25==0 for t in x[1:])
        # beta * u^3 = u modulo 3 is all that is needed for the trace obstruction.
        v = prod(prod(u,u),prod(u,x))
        assert len({(a-b)%3 for a,b in zip(v,u)}) == 1
    else:
        assert b > 2 and all(b % j for j in range(2,b)) and ell != b
        assert M == b*b and all((t+b-2)%M==0 for t in x[1:])


def evaluate(p,x):
    value = 0
    for t in p[::-1]:
        value = value*x+t
    return value


def verify_composition(res):
    # Recover the identity up to its scalar factor at n+1 distinct integers.
    f = res["coefficients_ascending"]
    P = res["period_polynomial"]
    k, b = res["blocks"],res["block_size"]
    assert len(f) == res['n']+1 == k*b+1 and f[-1]>0 and gcd(*f)==1
    for z in range(res["n"]+1):
        y = z-res["shift"]
        if b == 1:
            assert evaluate(f,z) == evaluate(P,y)
            continue
        if b == 4:
            value = -(y-5)**2*(y*y+10*y-90)
        else:
            a0,a1 = 2,y
            for _ in range(b):
                a0,a1 = a1,y*a1-a0
            value = a0-2
        v = res["A"]+res["D"]*value
        full = sum(t*v**j*res["r"]**(k-j) for j,t in enumerate(P))
        lead = (-res["D"] if b==4 else res["D"])**k
        assert evaluate(f,z)*lead == f[-1]*full


def check(maximum, sample=False):
    hist = Counter()
    digest = sha256()
    cases = []
    for n in range(1,maximum+1):
        for g in range(n+1):
            try:
                r = construct.build(n,g)
            except ValueError:
                assert g<n and gcd(n,g)<3
                hist["impossible"] += 1
                continue
            assert g==n or gcd(n,g)>=3
            b = r['block_size']
            verify_period(r)
            verify_composition(r)
            neg, pos = root_counts(r["coefficients_ascending"])
            assert neg == 0 and pos == r['real_roots'] >= g
            if g<n:
                assert pos>g
                h, k = g//b,n//b
                assert g%b==n%b==0 and pos==g+(k-h)*(2 if b==4 else 1)
            key = "all" if g==n else "none" if g==0 else "mixed"
            hist[key] += 1
            digest.update((json.dumps(r,sort_keys=True,separators=(',',':'))+'\n').encode())
            if sample and (n,g) in [(6,3),(8,4),(9,3),(10,5),(12,3),(12,4),(12,6),
                                     (12,8),(12,9),(16,4),(18,12),(20,8),(24,4)]:
                cases.append(r)
    stats = dict(max_degree=maximum, distribution=dict(hist), sha256=digest.hexdigest())
    if sample:
        stats["examples"]=cases
    return stats


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--max",type=int,default=24)
    p.add_argument("--examples",action="store_true")
    args=p.parse_args()
    print(json.dumps(check(args.max,args.examples),indent=2))
