"""Explore minimum useful degrees of graphs with a fixed set of contact labels."""
from homo68 import *
from verify68high import graphs
@cache
def net(k):
    t=[]
    for K in graphs(k):
        if min(map(int.bit_count,K))<1 or max(map(int.bit_count,K))>3:continue
        v=alphatable(K)
        if v[-1]>4:continue
        # An independent set can contain at most two F contacts, at most three
        # with one or more external, etc. Every marked endpoint has a support leg.
        if k>=6 and v[-1]>3:continue
        need=k+max(0,v[-1]-2,k-5)
        if k==6:need=k+1 # revisit e.g. 5 F and one nonF
        t.append((K,v,need))
    return t
def cut(r,g,d):
    n=len(g)
    v=max(max(map(int.bit_count,g)),4)
    c=(0,0,0,max(0,n-max(8,5+v)),n-5)
    return 274+4*n+cap(r,c,4*n-sum(d))[0]
def make(r,n,k,p,A,K,U,force=True):
    # p is initial graph here and K is the contacts. No unused marked vertices.
    m=len(p)
    assert n==k+m
    maxind=[max(x.bit_count()for x,q in enumerate(U) if x.bit_count()==q and (x>>i&1))for i in range(k)]
    lists=[]
    for i,x in enumerate(K):
        ones=1 if force else 0
        lo=max(ones,m+maxind[i]-9+ones)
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
            if force:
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
    start=monotonic()
    cutoff=Counter()
    raw=Counter();Z=[]
    for p in small_graphs(n-k,4):
        A=[x for x in arms(p,4) if 0<x.bit_count()<=3]
        if not A:continue
        for K,U,need in net(k):
            for G,d in make(4,n,k,p,A,K,U):
                raw[sum(d)]+=1
                excess=cut(4,G,d)-388
                if excess>=need:
                    cutoff[excess-need]+=1;Z.append([G,d,need])
    print(n,k,len(net(k)),sum(raw.values()),sorted(raw.items())[:5],sum(cutoff.values()),cutoff,round(monotonic()-start,2),flush=True)
    json.dump(Z,open('homocut%d_%d.json'%(n,k),'w'))
if __name__=='__main__':
    for k in map(int,sys.argv[1:]):
        for n in range(9,15):count(n,k)

