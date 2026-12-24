"""Independent evaluations on small sign arrays for Theorem H.

This is a consistency test, separate from the general proof in audit_five.py.
The numerical values of the polynomials are evaluated on arrays with exactly
9 columns so sqrt(m)=3. No floating point is used.
"""
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
from math import comb, prod, factorial
from functools import lru_cache
from fractions import Fraction as Q
import audit_five as cert
import json

if not __debug__:
    raise RuntimeError('Assertions required')

m=9
M=m**6
B=10**17

def fibers(w):
    d=defaultdict(list)
    for signs in product((-1,1),repeat=len(w)):
        d[sum(a*b for a,b in zip(w,signs))].append(signs)
    assert max(map(len,d.values()))<=5
    return list(d.values())

def columns(rows):
    # Actual e and y multiplied by 9.
    n=[0]*(1<<(len(rows)-1))
    z=n.copy()
    for col in zip(*rows):
        idx=sum(1<<i for i,a in enumerate(col[1:]) if a!=col[0])
        n[idx]+=1
        z[idx]+=3*col[0]
    return n,z

def data_value(k,cols):
    n,z=cols
    return prod(n[i] for i in k[0])*prod(z[i] for i in k[1])*m**(6-len(k[0])-len(k[1]))

@lru_cache(None)
def iid(n,j):
    # Expected jth power of three times the sum of n independent signs.
    v=sum(comb(n,h)*(3*(2*h-n))**j for h in range(n+1))
    assert v%(2**n)==0
    return v//(2**n)

def centered(k,cols):
    n,z=cols
    j=k[1].count(0)
    return (prod(n[i] for i in k[0])*(z[0]**j-iid(n[0],j))
            *prod(z[i] for i in k[1] if i)*m**(6-len(k[0])-len(k[1])))

def common_test(weights,d):
    count=0
    groups=fibers(weights)
    for s in range(1,6):
        keys=[key for t,key,v in d['common'] if s==t]
        # Each ordered subfamily has identical weight; group by column counts.
        c=Counter()
        for rows in groups:
            for sub in permutations(rows,s):
                n,z=columns(sub)
                c[tuple(n),tuple(z)]+=1
        count+=sum(c.values())
        for k in keys:
            assert sum(mult*centered(k,cols) for cols,mult in c.items())==0
    return count

def factor(tag,rows,cols):
    # Actual factor multiplied by 1000*M.
    v=1000*M
    for z in tag:
        if z=='unit_y2':
            v*=cols[0][0]**2*cols[1][0]**2
            v//=m**4
        elif z=='dist':
            b=sum(x==y for x,y in zip(*rows[:2]))
            v=v*(1000*b-223*m)//(1000*m)
        elif z=='cut4':
            b=sum((sum(c)//2)**2 for c in zip(*rows))
            v=v*(1000*b-223*m)//(1000*m)
        else:
            v=v*cols[0][z]//m
    return v

def direct(rows,d):
    """r*1000*B**2*M times the value after subtracting all the multipliers."""
    r=len(rows)
    cols=columns(rows)
    z=[3*sum(t) for t in rows]
    log=cert.logbound(r,B)
    v=1000*B*(B*sum(z)**2*m**4+r*r*(log*(z[0]**2*m**4-M)
                 -M*d['delta']-d['margin']*sum(x**6 for x in cols[1])))
    sub=[None]+[columns(rows[:s]) for s in range(1,r+1)]
    v-=1000*r*B*sum(comb(r,s)*q*centered(k,sub[s]) for s,k,q in d['common'] if s<=r)
    v-=r*B*sum(q*factor(tag,rows,cols) for s,tag,q in d['linear'] if s==r)
    for s,tag,terms,matrix in d['square']:
        if s!=r:continue
        sums=[0]*len(matrix[0])
        for k,index in terms:
            val=data_value(k,cols)
            if not val:continue
            if index<0:val=-val
            vec=matrix[abs(index)-1]
            for j,w in enumerate(vec):
                sums[j]+=w*val
        raw=r*factor(tag,rows,cols)*sum(x*x for x in sums)
        assert raw%(M*M)==0
        v-=raw//(M*M)
    return v

def polynomial_test(d):
    # Include a general array with no equal-sum restriction, and a real fiber.
    import random
    rng=random.Random(82713)
    ff=fibers((1,-2,2,3,-3,13,-29,61,127))
    count=0
    for r in range(1,6):
        polys=cert.polyr(r,d)[0]
        avg=cert.combine_orbits(r,polys)
        def evaluate(P,cols):
            return sum(sum(c*data_value(k,cols) for k,c in p.items())//m**j for j,p in enumerate(P))
        picks=[next(rows for rows in ff if len(rows)==r),
               [tuple(rng.choice((-1,1)) for _ in range(m)) for i in range(r)]]
        for rows in picks:
            assert direct(rows,d)==evaluate(polys,columns(rows))
            v=w=0
            for order in permutations(rows):
                count+=1
                v+=direct(order,d)
                w+=evaluate(avg,columns(order))
            assert v==w
    return count

def check():
    d=[cert.read_endpoint(s) for s in ['five-limit.json.gz','five-400.json.gz']]
    assert [x[:2] for x in d[0]['common']]==[x[:2] for x in d[1]['common']]
    systems=[(1,-2,2,3,-3,13,-29,61,127),(1,1,-2,2,-3,7,-19,41,89),
             (0,1,-1,3,7,19,-39,83,-168)]
    return dict(identities=len(d[0]['common']),ordered_tuples=[common_test(w,d[0]) for w in systems],
                direct_checks=[polynomial_test(a) for a in d])

if __name__=='__main__':
    print(json.dumps(check(),indent=2))
