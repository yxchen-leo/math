"""Exact small tests for the proof; the large-N estimate is a separate theorem."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import comb

def words(n):
    return list(product((0,1),repeat=n))

def act(rows,x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in rows)

def counts(rows,xx):
    return Counter(act(rows,x) for x in xx)

def largest(c):
    return F(max(c.values()),sum(c.values()))

def test():
    blocks=0
    for n in range(1,8):
        xx=words(n)
        for v in xx:
            d=tuple(v[i:]+v[:i] for i in range(n))
            for s in range(1,n+1):
                l=n-s+1
                c=counts(d[:s],xx)
                assert largest(c)**2<=F(sum(z*z for z in c.values()),len(xx)**2)
                signed=tuple(tuple(2*a-1 for a in row)for row in d[:s])
                q=largest(counts(signed,xx))
                assert q <= (n+1)*largest(c)
                a=tuple(row[:l] for row in reversed(signed))
                assert a==tuple(tuple(2*v[j+s-1-i]-1 for j in range(l)) for i in range(s))
                assert largest(counts(a,words(l)))<=2**(s-1)*q
                for total in (n,n+1,2*n+1):
                    assert len({i%total for i in range(1-s,l)})==n
                blocks+=1
    print('structured block tests',blocks)
    pairs=0
    for n in range(1,7):
        xx=words(n)
        acc=F()
        for u in xx:
            for v in xx:
                d=sum(a!=b for a,b in zip(u,v))
                outs=[sum((2*r-1)*(a-b) for a,b,r in zip(u,v,e)) for e in xx]
                c=outs.count(0)
                assert c==(0 if d%2 else 2**(n-d)*comb(d,d//2))
                assert d*c<=sum(map(abs,outs))
                assert sum(a*a for a in outs)==d*(1<<n)
                assert d*c*c<=(1<<n)**2
                acc+=F(1,2**d)
                pairs+=1
        assert acc==3**n
    print('independent row tests',pairs)
    # Fair-bit component of weight 1/4, remaining mass at zero.
    tests=0
    for m,n in ((1,4),(2,3),(3,3)):
        for a in product((-1,1),repeat=m*n):
            rows=[a[i*n:(i+1)*n]for i in range(m)]
            q=largest(counts(rows,words(n)))
            c=Counter()
            for x in words(n):
                c[act(rows,x)]+=7**(n-sum(x))
            p=F(max(c.values()),8**n)
            for r in (1,2,3,4,8,16,32):
                assert p**r<=(1+F(3,4)**r)**n * q
                tests+=1
    assert F(3,4)**32 < F(1,1024)
    assert (1+F(1,1024))**100 < 2
    print('tensor comparisons',tests)
    print('PASS')
if __name__=='__main__':
    test()
