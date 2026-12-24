"""Exact finite cross-checks for the order-three theorem, Python 3.10+."""
from math import comb
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from collections import Counter
from check_forest import matrices, iso, evaluate, forest
import json


@cache
def charge(n, m, b):
    if b in (0, n):
        return Q(1)
    s, r = divmod(m*b, n)
    def w(i):
        return Q(comb(n,m), comb(n-b,m-i))*Q(m,n)**i * Q(n-m,n)**(b-i)
    return w(s)**(n-r) * (w(s+1)**r if r else 1)


@cache
def peak(n, m, b):
    return Q(max(comb(b, s)*comb(n-b, m-s) for s in range(min(m,b)+1)), comb(n,m))


def select(b):
    n = sum(b[0])
    edges = sorted((b[i][j],i,j) for i in range(3) for j in range(3))
    f, residual = edges[:3], edges[3:]
    if len(set(v for v,i,j in edges)) == 1:
        f = [e for e in edges if e[1]==e[2]]
        residual = [e for e in edges if e[1]!=e[2]]
    t = f[-1][0]
    assert 3*t <= n
    cycle = [e for e in residual if forest(3,[(i,j) for w,i,j in residual if (w,i,j)!=e])]
    assert len(cycle) in (4,6)
    assert all(t<=w<=n-t for w,i,j in cycle)
    if 3*t==n:
        cycle=[e for e in cycle if e[0]==t]
    assert cycle
    return f, cycle


def main():
    peaks = edge_charges = graphs = exact = cost = uniform_exception = labelled = 0
    examples = []
    for n in range(2,81):
        for m in range(1,n//2+1):
            for b in range(n//2+1):
                a = charge(n,m,b)
                if b:
                    assert a**2 > Q(n-b,n)**n
                if b<=1:
                    assert a==1
                if m==1 and 3*b<=n:
                    assert a**3 >= Q(n-b,n)**n
                edge_charges += 1
                if m>=3 and n>=7:
                    assert peak(n,m,b)**2 <= max(Q(2,3),Q(n-b,n))**3
                    peaks += 1
    for n in range(2,16):
        reps = Counter(iso(b) for b in matrices(n, ((n,)*3,)*3))
        for b,freq in reps.items():
            graphs += 1
            f, options=select(b)
            for m in range(1,n//2+1):
                labelled += freq * (1 if 2*m==n else 2)
                is_perm=all(v==0 or v==n for row in b for v in row)
                rho=charge(n,m,f[0][0])*charge(n,m,f[1][0])*charge(n,m,f[2][0])
                H=min(peak(n,m,e[0]) for e in options)
                value=rho/H**n
                if n==6 and m==3 and b==((2,2,2),)*3:
                    assert Q(20**3,3**9)*(1+18*Q(3,4)**4)>1
                    uniform_exception+=1
                else:
                    assert value>=1 and (value==1)==is_perm
                cost+=1
                if n<=10 or (n,m,b) in [(12,4,((4,4,4),)*3),(15,6,((5,5,5),)*3)]:
                    r=evaluate(b,m)
                    z=Q(r['full'])
                    assert z**n >= value
                    assert z>=1 and (z==1)==is_perm
                    exact+=1
                    if b in [((3,3,3),)*3, ((2,2,2),)*3, ((4,4,4),)*3, ((5,5,5),)*3] and m>=3:
                        examples.append(dict(n=n,m=m,b=b,full=str(z),H=str(H),
                                             lower_bound_power_n=str(value)))
    print(json.dumps(dict(totals=dict(graph_orbits=graphs,
         orbits_and_margins=cost, labelled_including_complements=labelled,
         direct_evaluations=exact, peak_checks=peaks, charge_checks=edge_charges,
         uniform_six_exception=uniform_exception), examples=examples), indent=2))


if __name__=='__main__':
    main()
