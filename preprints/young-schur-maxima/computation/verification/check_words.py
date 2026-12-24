"""Exact tests for the distribution of prefix roundings and its signed extension."""
from itertools import accumulate, combinations, combinations_with_replacement, product
from collections import Counter

def diffs(v):
    return tuple(b-a for a,b in zip(v,v[1:]))

def variation(x,y):
    return sum(abs(x[k]-y[k]) for k in set(x)|set(y))

def check(q,d):
    # All nondecreasing cell means from the grid {0/d,...,d/d}.
    n=tied=integral=0
    prefixes=[(w,tuple(accumulate(w,initial=0))) for w in product((0,1),repeat=q)]
    pairs=list(combinations(range(q+1),2))
    for slopes in combinations_with_replacement(range(d+1),q):
        m=tuple(accumulate(slopes,initial=0))
        a=[v%d for v in m]
        k=[v//d for v in m]
        order=sorted(range(q+1),key=a.__getitem__)
        tied+=int(len(set(a))<q+1)
        integral+=int(not any(a))
        cuts=[]
        for i in range(q+1):
            p=set(order[i+1:])
            cuts.append(diffs([u+int(j in p) for j,u in enumerate(k)]))
        def signed(x,mass):
            v=[x[j] for j in order]+[mass]
            c=Counter()
            for h,j,w in zip(v,v[1:],cuts):
                c[w]+=j-h
            assert sum(c.values())==mass
            return c
        # The common uniform offset only needs d equally weighted cells.
        sample=Counter(diffs([(v+b)//d for v in m]) for b in range(d))
        assert variation(signed(a,d),sample)==0
        loc=[(i,j,(m[j]-m[i])//d,(m[j]-m[i]+d-1)//d) for i,j in pairs]
        for w,x in prefixes:
            n+=1
            y=[v-u for v,u in zip(x,k)]
            s=signed(y,1)
            cost=sum(min(abs(x[j]-x[i]-l),abs(x[j]-x[i]-r))**2 for i,j,l,r in loc)
            assert variation(s,Counter([w]))<=8*cost
            if cost==0:
                assert sample[w]>0
    return n,tied,integral

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks=[check(q,4) for q in range(1,9)]
    print("PASS bivariate tests of words and rational profiles:",sum(x[0] for x in checks))
    print("Profiles with fractional ties:",sum(x[1] for x in checks))
    print("Profiles with only integral prefix means:",sum(x[2] for x in checks))
