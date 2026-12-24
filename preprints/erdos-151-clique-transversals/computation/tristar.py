"""Extension test at the three corners of an essential triangle."""
from critical import *

def linktype(g,i,j):
    P = [w for w in bits(g[i]) if w!=j]
    Q = [w for w in bits(g[j]) if w!=i]
    assert (g[i]>>j)&1 and not set(P)&set(Q)
    order=P+Q+[t for t in range(len(g)) if t not in P+Q+[i,j]]
    h=tuple(sum(1 << b for b,z in enumerate(order) if g[a]>>z&1) for a in order)
    return (len(P),len(Q),h)

@lru_cache(None)
def choices(data):
    p,q,h=data
    n=len(h)
    full,*masks=star_assignments(n)
    rows=[(masks[i]&masks[j], full ^ (masks[i]|masks[j]))
          for i in range(n) for j in bits(h[i]) if i<j]
    res=set()
    def go(i,s):
        if not s:return
        if i==len(rows):
            for r in range(n-1,p+q-1,-1):
                w = 1<<r
                s=(s|(s>>w))&((1<<w)-1)
            res.add(s)
        else:
            a,b=rows[i]
            go(i+1,s&~a)
            go(i+1,s&~b)
    go(0,full)
    return res

@lru_cache(None)
def candidates(data):
    p,q,h=data
    allp,allq=(1<<p)-1,(1<<q)-1
    result={}
    for M in choices(data):
        for m in bits(M):
            x=m & allp
            y=m >> p
            if x==allp or y==allq:continue
            # Outside endpoints have some fixed masks e,f. Every assignment
            # at this corner compatible with red on both spokes must also
            # rule out setting either of them blue.
            def can(X):
                for e in range(allp+1):
                    if x&e or (x|e)==allp:continue
                    for f in range(allq+1):
                        if y&f or (y|f)==allq:continue
                        if all((t&(e|(f<<p))) or
                               ((t&allp)|e != allp and (t>>p)|f != allq)
                               for t in bits(X)):
                            return True
                return False
            if can(M):
                result.setdefault(m,[]).append(M)
    return {(m,M) for m,l in result.items() for M in antichain(l)}

def listing(n):
    reps={}
    for g in classes(n):
        viable=True
        for i in range(n):
            for j in bits(g[i]):
                if j<i: continue
                x=linktype(g,i,j)
                if x[0]>x[1]:x=linktype(g,j,i)
                if x not in reps:reps[x]=len(candidates(x))
                if not reps[x]:viable=False
        if not viable:print('OUT',g)
    print(n,len(reps),Counter((p,q,v) for (p,q,h),v in reps.items()))

if __name__=='__main__':
    for a in sys.argv[1:] or ['8','9']:listing(int(a))

