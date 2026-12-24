"""Finite ingredients in the proof for all 4 by 4 matrices.

Python 3.10+. Standard library only. All proof comparisons use integers or
fractions. Log bounds come from a positive rational series with a tail bound.
Run with assertions enabled. No network access needed.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from math import comb, lcm, prod
import json

if not __debug__:
    raise RuntimeError('run without -O')

S = 10**25
J = 30


def small_log(a, b):
    """Bounds for S*log(a/b) when 1 <= a/b <= 2."""
    assert 0 < b <= a <= 2*b
    z = Q(a-b, a+b)
    lo = sum(2*S*z**(2*j+1)/(2*j+1) for j in range(J))
    hi = lo + 2*S*z**(2*J+1) / ((2*J+1)*(1-z*z))
    return (lo.numerator // lo.denominator, -((-hi.numerator)//hi.denominator))


log2 = small_log(2, 1)


@cache
def ln(n):
    assert isinstance(n, int) and n > 0
    k = n.bit_length()-1
    a, b = small_log(n, 1 << k)
    return a+k*log2[0], b+k*log2[1]


@cache
def facts(n):
    assert n >= 0
    if not n:
        return 0, 0
    l, h = facts(n-1)
    a, b = ln(n)
    return l+a, h+b


@cache
def choose(n, m):
    assert 0 <= m <= n
    a,b = facts(n)
    c,d = facts(m)
    e,f = facts(n-m)
    return a-d-f, b-c-e


def parts(n, k=4, lo=0):
    """Nondecreasing k-part weak partitions."""
    if k==1:
        if lo<=n:
            yield (n,)
        return
    for t in range(lo, n//k+1):
        for rest in parts(n-t, k-1, t):
            yield (t,) + rest


def poisson(j):
    """Bounds on S*L_j, where L_j=j-j*log(j)+log(j!), L_0=0."""
    if j==0:
        return 0,0
    a,b=ln(j)
    l,h=facts(j)
    return j*S-j*b+l, j*S-j*a+h


def poisson_check():
    out=[]
    for m in range(2,12):
        lo, hi = poisson(m)
        def upper(a):
            v=sum((m*m + 3*(m-i)**2)*(hi-poisson(m-i)[0]) for i in a)
            return v-m*m*lo
        rows=[a for a in parts(m) if max(a)<m]
        w,a=max((upper(a),a) for a in rows)
        assert 7*w < -m*m*S
        out.append(dict(m=m, rows=len(rows), worst=a,
                        gap_lower_1000=(-w*1000)//(m*m*S)))
    return out


def finite_coefficients(n, m):
    """Upper bounds in units of 1/(S*n^3) for log(g) and each weighted loss."""
    assert 1 <= m <= n//2
    c0,c1=choose(n,m)
    p0,p1=ln(m)
    q0,q1=ln(n-m)
    a0,a1=ln(n)
    base=(c1 + m*p1 + (n-m)*q1-n*a0)*n**3
    weights=[]
    for b in range(n):
        i,r=divmod(b*m,n)
        loss=(n-r)*choose(n-b,m-i)[1] - n*c0
        if r:
            loss+=r*choose(n-b,m-i-1)[1]
        loss-=b*(m*p0+(n-m)*q0-n*a1)
        weights.append((n*n+3*(n-b)**2)*loss)
    return base,weights


def finite_rows():
    """Maximize the rigorous upper bound by a small dynamic program."""
    exceptions={(4,2):2,(6,3):2,(8,4):2,(9,3):3,(10,5):2,(12,4):3}
    summary=[]
    count=0
    for m in range(1,12):
        for n in range(2*m,8*m):
            count+=1
            c,w=finite_coefficients(n,m)
            prev={0:0}
            for _ in range(4):
                nxt={}
                for u,v in prev.items():
                    for t in range(min(n,n-u+1)):
                        a=v+w[t]
                        if u+t not in nxt or nxt[u+t]<a:
                            nxt[u+t]=a
                prev=nxt
            maximum=prev[n]+c
            if (n,m) not in exceptions:
                assert maximum<0,(n,m,maximum)
                continue
            d=exceptions[(n,m)]
            rows=[(c+sum(w[t] for t in a),a) for a in parts(n) if max(a)<n]
            assert max(rows)[0]==maximum
            v,a=max((v,a)for v,a in rows if any(i%d for i in a))
            assert maximum>=0 and maximum+v<0
            summary.append(dict(n=n,m=m,divisor=d,
                score_upper_millionths=-((-maximum*10**6)//(S*n**3)),
                worst_nondivisible=a,
                nondivisible_upper_millionths=-((-v*10**6)//(S*n**3))))
    assert count==396 and len(summary)==6
    return summary


def rows(n, bounds):
    if not bounds:
        if n==0:
            yield ()
        return
    for t in range(max(0,n-sum(bounds[1:])), min(bounds[0],n)+1):
        for tail in rows(n-t,bounds[1:]):
            yield (t,)+tail


def all_b(n, remaining=None, depth=0):
    if remaining is None:
        remaining=(n,)*4
    if depth==3:
        assert sum(remaining)==n
        yield (remaining,)
        return
    for r in rows(n, remaining):
        for u in all_b(n, tuple(map(int.__sub__,remaining,r)),depth+1):
            yield (r,)+u


def ordered(a):
    return tuple(sorted(a))


@cache
def canonical(b):
    return min(ordered(tuple(r[j] for j in p) for r in b)
               for p in permutations(range(4)))


@cache
def row_weights(n,m,b):
    """Integer weights after clearing independent denominators in one row."""
    data=[]
    for a in rows(m,b):
        numerator=prod(comb(v,u) for v,u in zip(b,a))
        denominator=prod(comb(n-v,m-u) for v,u in zip(b,a))
        assert denominator>0
        data.append((a,numerator,denominator))
    common=lcm(*(e for _,_,e in data))
    return common,[(a,c*(common//e)) for a,c,e in data]


def value(n,m,b):
    assert len(b)==4 and all(sum(v)==n for v in (*b,*zip(*b)))
    dp={(0,)*4:1}
    den=1
    for r in b:
        h,data=row_weights(n,m,r)
        den*=h
        nxt=Counter()
        for state,t in dp.items():
            for a,w in data:
                f=tuple(map(int.__add__,a,state))
                if max(f)<=m:
                    nxt[f]+=w*t
        dp=nxt
    return Q(dp[(m,)*4]*comb(n,m)**8,den)


def exception_check(items):
    for item in items:
        n,m,d=item['n'],item['m'],item['divisor']
        small=n//d
        assert n==d*small
        reps=Counter(canonical(ordered(b)) for b in all_b(small))
        count=0
        worst=None
        for a in reps:
            b=tuple(tuple(d*t for t in r)for r in a)
            z=value(n,m,b)
            scaled=all(x in (0,n) for row in b for x in row)
            assert z>=1 and (z==1)==scaled
            if not scaled and (worst is None or z<worst):
                worst=z
            count+=1
        item.update(orbit_count=count,labelled=sum(reps.values()),
                    least_nonpermutation_value=str(worst))


def main():
    table=poisson_check()
    items=finite_rows()
    exception_check(items)
    print(json.dumps(dict(
        totals=dict(lattice_rows=sum(v['rows'] for v in table),
            small_parameters=396,exceptional_parameters=len(items),
            matrix_orbits=sum(v['orbit_count']for v in items),
            labelled_matrices=sum(v['labelled']for v in items)),
        log_units=S,log_terms=J,poisson=table,exceptions=items),indent=2))


if __name__=='__main__':
    main()
