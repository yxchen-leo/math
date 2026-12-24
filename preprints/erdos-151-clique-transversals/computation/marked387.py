"""Row graphs with all edges among contacts incompatible."""
from verify68rows import *
from verify68high import canonical,independent,free_exists,combinations
import sys
from verify68high import graphs

def enlarge(g,m):
    n=len(g)
    return tuple(t | ((m>>i&1)<<n) for i,t in enumerate(g))+(m,)

def arms(g,r):
    n=len(g)
    deg=list(map(int.bit_count,g))
    must=sum(1<<i for i,v in enumerate(deg) if v<n-[0,2,5,8][r-1])
    opts=[i for i,v in enumerate(deg)if v<r and not(must>>i&1)]
    out=[]
    for k in range(max(0,n-[0,2,5,8][r-1]-must.bit_count()),r+1-must.bit_count()):
        for more in combinations(opts,k):
            b=must|sum(1<<i for i in more)
            if any(not independent(g,g[i]&b)for i in bits(b)):continue
            if not free_exists(enlarge(g,b),r):out.append(b)
    return out

def compatible(g,k,r):
    n=len(g)
    # Contacts have the top k indices.
    H=[sum(1<<j for j in bits(a) if not g[j]&a or (i>=n-k and j>=n-k))for i,a in enumerate(g)]
    def has(S,T,e):
        if e==1:return bool(T)
        while T.bit_count()>=e:
            x=T.bit_length()-1
            T^=1<<x
            W=T&~H[x]
            for j in bits(g[x]&S):W&=~g[j]
            if has(S|1<<x,W,e-1):return True
        return False
    return not has(0,(1<<n)-1,r+1)
@cache
def net(k):
    t=[]
    for K in graphs(k):
        if min(map(int.bit_count,K))<1 or max(map(int.bit_count,K))>3:continue
        v=alphatable(K)
        if v[-1]>4:continue
        t.append((K,v))
    return t
def cut(r,g,d):
    n=len(g)
    v=max(max(map(int.bit_count,g)),4)
    c=(0,0,0,max(0,n-max(8,5+v)),n-5)
    return 274+4*n+cap(r,c,4*n-sum(d))[0]
def make(r,n,k,p,A,K,U):
    # p is initial graph here and K is the contacts. No unused marked vertices.
    m=len(p)
    assert n==k+m
    maxind=[max(x.bit_count()for x,q in enumerate(U) if x.bit_count()==q and (x>>i&1))for i in range(k)]
    lists=[]
    for i,x in enumerate(K):
        lo=max(1,m+maxind[i]-8)
        hi=4-x.bit_count()
        if lo>hi:return
        Q=[a for a in A if lo<=a.bit_count()<=hi]
        if not Q:return
        lists.append(Q)
    # Start at a maximum degree, join to as many fixed neighbors as possible.
    order=[]
    for z in range(k):order.append(max((i for i in range(k)if i not in order),key=lambda i:(-len(lists[i]),sum(K[i]>>a&1 for a in order))))
    P=[None]*k
    mark=[0]*m
    def rec(pos,G):
        if pos==k:
            r1=[x.bit_count()+U[w] for x,w in zip(p,mark)]+[K[i].bit_count()+P[i].bit_count()for i in order]
            yield G,r1
            return
        i=order[pos]
        near=[j for j in order[:pos] if K[i]>>j&1]
        link=sum(1<<(m+a) for a,j in enumerate(order[:pos]) if K[i]>>j&1)
        for a in lists[i]:
            if any(j<i and (K[i]^K[j])&~((1<<i)|(1<<j))==0 and P[j]>a for j in order[:pos]):continue
            if any(not independent(p,P[j]&a) for j in near):continue
            if any(p[z].bit_count()+U[mark[z]|(1<<i)]>r for z in bits(a)):continue
            # Each contact must have at least one marked edge on a row triangle.
            if len(near)==K[i].bit_count() and not any(a&P[j]for j in near):continue
            stop=False
            for j in near:
                if a&P[j]:continue
                if any(K[j]>>h&1 and P[j]&P[h]for h in order[:pos]):continue
                if not any(K[j]>>h&1 for h in order[pos+1:]):stop=True;break
            if stop:continue
            H=enlarge(G,a|link)
            if pos and not compatible(H,pos+1,r):continue
            P[i]=a
            for z in bits(a):mark[z]|=1<<i
            yield from rec(pos+1,H)
            for z in bits(a):mark[z]^=1<<i
    yield from rec(0,p)
def count(n,k):
    # Each endpoint of a conflicting pair lying in a row triangle is special.
    # Ordinary rows occupy the low positions. We use all constructed labels,
    # with no deduplication by the underlying, unmarked graph.
    start=monotonic()
    D=Counter()
    goal=387+k
    for p in small_graphs(n-k,4):
        A=[x for x in arms(p,4) if 0<x.bit_count()<=3]
        if not A:continue
        for K,U in net(k):
            for G,d in make(4,n,k,p,A,K,U):
                D['all']+=1
                if cut(4,G,d)<goal:continue
                D['coarse']+=1
                c=costs(G,4,rows=d)
                if 274+4*n+cap(4,c,4*n-sum(d))[0]<goal:continue
                D['tight']+=1
                if maximal(G,4,goal-337-4*n,c,d):
                    D['left']+=1
                    if D['left']<4:print('kept',n,k,G,d,c,flush=True)
    print('labels',n,k,sorted(D.items()),round(monotonic()-start,2),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions are required')
    for k in list(map(int,sys.argv[1:])) or [2,3,4,5]:
        for n in range(8,15):count(n,k)
