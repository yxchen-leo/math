"""Search for rational split polynomial identities by reduction and lifting.

This is a discovery tool. A positive result is checked in Q[X]. A failed
search is NOT a proof that no identity exists. The modular search takes a
vertex of minimum multiplicity in the largest fibre at infinity, P and Q monic, P - Q = c R, deg(P) = deg(Q) = d,
deg(R) = d-e, and d+1 distinct finite roots in all.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from time import perf_counter
import argparse
import json


def compositions(d, k):
    for choices in combinations(range(1, d), k - 1):
        yield tuple(b - a for a, b in zip((0,) + choices, choices + (d,)))


def expand(terms):
    a = [1]
    for t, mult in terms:
        for _ in range(mult):
            a = [u - t * v for u, v in zip([0]+a, a+[0])]
    return a


def diff(P, Q, R, c):
    a, b, t = map(expand, (P, Q, R))
    return [u-v-c*w for u, v, w in zip(a, b, t+[0]*(len(a)-len(t)))]


def eval_fact(P, s, p):
    return prod(pow(s-x, e, p) for x, e in P) % p


def small_subsets(xs, count, total, start=0):
    """Return the indices in the chosen subset of the sorted list xs."""
    if not count:
        if total == 0:
            yield ()
        return
    if len(xs)-start < count or xs[start][0]*count > total or xs[-1][0]*count < total:
        return
    for i in range(start, len(xs)-count+1):
        a = xs[i][0]
        if a*count > total:
            break
        for rest in small_subsets(xs, count-1, total-a, i+1):
            yield (i,) + rest


def modular(d, p):
    """Put a vertex of minimal multiplicity in the largest fibre at infinity.

    Write T for the monic product of all d+1 finite linear factors.
    If the multiplicity at infinity is h, (P/Q)'/(P/Q) = -h c R/T.
    Thus h P(t)/T'(t) = e_t on Q and -e_t on R. Similarly
    h Q(t)/T'(t) = e_t on P. The multiplicity h is at most two.
    """
    assert p > d and d >= 2
    domain = list(range(p))
    for extra in combinations(range(2, p), p-d-1):
        S = tuple(x for x in domain if x not in extra)
        norm = {x: -prod(x-a for a in extra) % p for x in S}
        powers = {(x,y): [pow(x-y, a, p) for a in range(d+1)] for x in S for y in S if x != y}
        for k in range(1, (d+2)//3+1):
            base = (0,) if k == 1 else (0, 1)
            exps = [e for e in compositions(d,k)
                    if k < 2 or (e[0] >= e[1] and e[1] == max(e[1:]))]
            for add in combinations(S[2:], k-len(base)):
                roots = base + add
                rest = [x for x in S if x not in roots]
                tbl = [(x,norm[x],tuple(powers[x,t] for t in roots)) for x in rest]
                for e in exps:
                    vals = [(z*prod(v[j] for v,j in zip(vs,e)) % p,x) for x,z,vs in tbl]
                    for h in (1,2):
                        values = vals if h == 1 else [(2*v%p,x) for v,x in vals]
                        rsize = (sum(v for v,x in values)-h)//p
                        qsize = len(values)-rsize
                        if qsize < k or qsize > rsize+1 or h*(rsize+1)>d:
                            continue
                        values.sort()
                        if sum(v for v,x in values[:qsize]) > d:
                            continue
                        P = tuple(zip(roots,e))
                        for ids in small_subsets(values,qsize,d):
                            Q = tuple((values[i][1],values[i][0]) for i in ids)
                            if k == 1 and not any(x == 1 for x,a in Q):
                                continue
                            if any(h*eval_fact(Q,x,p)*norm[x] % p != a for x,a in P):
                                continue
                            R = tuple((x,p-v) for i,(v,x) in enumerate(values) if i not in ids)
                            if sum(a for _,a in R) != d-h or any(a<h for _,a in R):
                                continue
                            c = (expand(P)[d-h]-expand(Q)[d-h]) % p
                            if c and all(v % p == 0 for v in diff(P,Q,R,c)):
                                yield P,Q,R,c

def canonical(P,Q,R,p):
    """A key independent of the simple vertex placed at infinity."""
    h = sum(e for _,e in P)-sum(e for _,e in R)
    three = (P,Q,R+((None,h),))
    def val(a, b, x):
        if x == a:
            return None
        if a is None:
            return (x-b) % p
        if b is None:
            return 0 if x is None else pow(x-a, -1, p)
        if x is None:
            return 1
        return (x-b)*pow(x-a,-1,p) % p
    # Infinity is simple, choose two additional points for 0 and 1.
    flat = [x for g in three for x,a in g]
    emin = min(e for g in three for _,e in g)
    simple = [x for g in three for x,a in g if a == emin]
    def keys():
        for a in simple:
            for b in flat:
                if a == b:
                    continue
                image = {x: val(a,b,x) for x in flat}
                for z in flat:
                    if z in (a,b):
                        continue
                    r = pow(image[z],-1,p)
                    yield tuple(sorted(tuple(sorted((p if x==a else image[x]*r % p,e)
                                     for x,e in g)) for g in three))
    return min(keys())


def inverse(mat, p):
    n = len(mat)
    data = [[a % p for a in row] + [int(i==j) for j in range(n)] for i,row in enumerate(mat)]
    for j in range(n):
        i = next((i for i in range(j,n) if data[i][j]),None)
        if i is None:
            return None
        data[i],data[j] = data[j],data[i]
        k = pow(data[j][j],-1,p)
        data[j] = [(k*x) % p for x in data[j]]
        for i in range(n):
            if i != j:
                t = data[i][j]
                data[i] = [(x-t*y) % p for x,y in zip(data[i],data[j])]
    return [row[n:] for row in data]


def rational(r, mod):
    limit = isqrt((mod-1)//2)
    a, b, u, v = mod, r % mod, 0, 1
    while abs(b) > limit:
        q = a//b
        a,b = b,a-q*b
        u,v = v,u-q*v
    if abs(v) > limit or not v or gcd(v,b) != 1:
        return None
    return F(b,v)


def lift(P,Q,R,c,p,steps):
    d = sum(e for x,e in P)
    roots = [x for g in (P,Q,R) for x,e in g]
    var = [i for i,x in enumerate(roots) if x not in (0,1)]
    assert len(var) == d-1
    cols = []
    for g,mul in zip((P,Q,R),(-1,1,c)):
        for x,e in g:
            if x in (0,1):
                continue
            poly = expand([(t,f-(t==x)) for t,f in g])
            cols.append([e*mul*j for j in poly] + [0]*(d-len(poly)))
    cols.append([-v for v in expand(R)] + [0]*(d-len(expand(R))))
    inv = inverse(list(zip(*cols)),p)
    if inv is None:
        return 'singular'
    def replace(rs):
        it = iter(rs)
        return tuple(tuple((next(it),e) for x,e in g) for g in (P,Q,R))
    mod = p
    for step in range(1,steps+1):
        f = diff(*replace(roots),c)
        assert all(y % mod == 0 for y in f)
        rhs = [-y//mod % p for y in f]
        delta = [sum(a*b for a,b in zip(row,rhs)) % p for row in inv]
        for i,v in zip(var,delta):
            roots[i] += v*mod
        c += delta[-1]*mod
        mod *= p
        if step in (1,3,7,15,31,63,127,steps):
            rs = [rational(x,mod) for x in roots]
            if None in rs or len(set(rs)) != len(rs):
                continue
            Ps,Qs,Rs = replace(rs)
            deg = sum(a for x,a in Rs)
            val = expand(Ps)[deg] - expand(Qs)[deg]
            if val and not any(diff(Ps,Qs,Rs,val)):
                return Ps,Qs,Rs,val
    return None


def integral_form(P,Q,R,c):
    den = lcm(*(x.denominator for g in (P,Q,R) for x,_ in g))
    points = [int(den*x) for g in (P,Q,R) for x,_ in g]
    start = min(points)
    step = gcd(*(x-start for x in points))
    new = [sorted([((int(den*x)-start)//step,e) for x,e in g]) for g in (P,Q,R)]
    h = sum(a for x,a in P)-sum(a for x,a in R)
    C = c*(F(den,step)**h)
    assert C.denominator == 1 and C and not any(diff(*new,C))
    if C < 0:
        new[0],new[1] = new[1],new[0]
    return new + [int(abs(C))]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('degrees', type=int, nargs='+')
    ap.add_argument('--steps', type=int, default=48)
    args = ap.parse_args()
    for d in args.degrees:
        p = next(x for x in range(d+1,2*d+1) if all(x%j for j in range(2,isqrt(x)+1)))
        start = perf_counter()
        seen = set()
        hits = singular = count = 0
        for P,Q,R,c in modular(d,p):
            count += 1
            key = canonical(P,Q,R,p)
            if key in seen:
                continue
            seen.add(key)
            answer = lift(P,Q,R,c,p,args.steps)
            if answer == 'singular':
                singular += 1
            elif answer is not None:
                hits += 1
                print(json.dumps(dict(degree=d,identity=integral_form(*answer))), flush=True)
        print(json.dumps(dict(degree=d, prime=p, modular=count, classes=len(seen),
                              rational=hits, singular=singular, seconds=round(perf_counter()-start,3))), flush=True)


if __name__ == '__main__':
    main()
