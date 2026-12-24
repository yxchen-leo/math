"""Integer checks using Ramanujan sums and direct linear algebra.
The group graph is assembled on triples directly, without analysis of fibres.
The comparison module is imported only after computing the independent data.
"""
from functools import lru_cache
from math import gcd,lcm
from itertools import product
from collections import Counter
import json
import edge_ramanujan as b

if not __debug__: raise RuntimeError("Enable Python assertions")

def classify():
    results={}
    count=0
    for E in (1,-1,2,-2,3,-3,4,-4):
        out={}
        for q in range(1,[201,263,50,6][abs(E)-1]+1):
            count+=1
            a=b.determinant(q,E,0,q)
            if q>1:
                c=b.determinant(q,E,1,q-1)
                a=[u-v for u,v in zip(a,c)]
            a[0]+=2*(-1)**q
            assert a[1:]==a[:0:-1]
            h=b.ram(q)
            total=sum(x*y for x,y in zip(a,h))
            t=sum(v*sum(x*y for x,y in zip(a,h[-j:]+h[:-j])) for j,v in enumerate(a))
            assert h[0]*t>=total**2
            if t<=16*h[0]:
                assert total%h[0]==0 and total**2==t*h[0]
                out[q]=total//h[0]
        results[E]=out
    return results,count

@lru_cache(None)
def exact(n,k,l):
    # Mean and mean square over all primitive roots of unity of order n.
    c=b.ram(n)
    exps=k,-k,l,-l
    m=sum(c[x%n] for x in exps)
    v=sum(c[(x+y)%n] for x in exps for y in exps)
    assert m*m<=v*c[0]
    if m*m==v*c[0]:
        assert m%c[0]==0
        return m//c[0]

def pairs(r,s):
    n=lcm(r,s)
    return Counter(exact(n,k*n//r,l*n//s) for k in range(r) for l in range(s))

def raw_graph(n):
    # x,y,z coordinates in Z/n. Steps by right multiplication.
    rows=[]
    def index(i,j,k):return (i%n)*n*n+(j%n)*n+(k%n)
    for i,j,k in product(range(n),repeat=3):
        rows.append(Counter([index(i-1,j,k),index(i+1,j,k),
                             index(i,j+1,k+i),index(i,j-1,k-i)]))
    assert all(rows[v][u]==c for u,row in enumerate(rows) for v,c in row.items())
    return rows

def exact_kernel(rows,E):
    # Sparse row elimination over Q using primitive integer rows.
    basis={}
    for i,row in enumerate(rows):
        r=dict(row)
        r[i]=r.get(i,0)-E
        while r:
            j=min(r)
            if not r[j]:
                del r[j]
                continue
            if j not in basis:
                t=gcd(*r.values())
                basis[j]={k:x//t for k,x in r.items() if x}
                break
            b=basis[j]
            u,v=b[j],r[j]
            r={k:u*r.get(k,0)-v*b.get(k,0) for k in r.keys()|b.keys() if k!=j}
            # Control coefficient growth.
            if r and max(abs(x).bit_length() for x in r.values())>200:
                t=gcd(*r.values())
                r={k:x//t for k,x in r.items() if x}
    return len(rows)-len(basis)

def null(n):
    @lru_cache(None)
    def L(m):return sum(m//gcd(m,i) for i in range(m))
    if n%2:return 0
    m=n
    while not m%2:m//=2
    if n%4:return 4*m*m-2*L(m)
    return 2*n*m+2*L(n)-4*L(m)

def main():
    results,trials=classify()
    table={(r,s):pairs(r,s) for r in range(1,31) for s in range(1,31)}
    direct={}
    for n in range(1,7):
        mat=raw_graph(n)
        direct[n]=[exact_kernel(mat,E) for E in range(-4,5)]
    import floquet as f
    assert trials==1040
    for E,y in results.items():
        assert y=={q:f.eig(q,E)[0] for q in range(1,264) if f.eig(q,E)}
    for (r,s),line in table.items():
        assert all(line[m]==f.count(r,s,m) for m in range(-4,5))
    for n,t in direct.items():
        assert t==[f.heisenberg(n,E) for E in range(-4,5)]
    for n in range(1,241):
        assert f.heisenberg(n,0)==null(n)
    return dict(nonzero_cases=trials,integer_values=results,pair_counts_checked=len(table)*9,
                direct_integer_kernels=direct,nullity_formula_tests=240)
if __name__=='__main__':print(json.dumps(main(),indent=2))
