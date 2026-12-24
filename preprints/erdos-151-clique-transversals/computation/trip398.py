from verify67ten397 import *
def process(g,b):
    D=sum(map(int.bit_count,g));m=len(g);r=m-4;Q=m*3-D-b*r
    if Q<0:return
    V=defaultdict(list)
    for v,X in enumeratecolumns(g,3,4,r+1):
        V[sum(v)].append(X)
    @cache
    def can(M):return all(fit(g,X,M[:j]+M[j+1:])for j,X in enumerate(M))
    @cache
    def relate(M):return joint(g,M,tuple(range(len(M))))
    def valid(M):
        if any(sum(sum(1 for x in X if x>>i&1)-1 for X in M)+g[i].bit_count()>3 for i in range(m)):return False
        return can(M)
    print(m,g,Q,len(V[r]),len(V[r+1]),flush=True)
    for n in range(b-Q,b+1):
        if n>5:continue
        q=max(0,2*(b-n)-Q)
        stats=Counter()
        for M in combinations_with_replacement(V[r],n):
            if not valid(M):continue
            if relate(M):continue
            stats[0]+=1
            def walk(start,L,left):
                if not left:
                    stats['left']+=1
                    if stats['left']==1:print('survive',L,flush=True)
                    return
                for j in range(start,len(V[r+1])):
                    T=L+(V[r+1][j],)
                    if not valid(T):continue
                    stats[len(T),'fit']+=1
                    if any(relate(u+(T[-1],))for u in combinations(L,min(len(L),2))):continue
                    stats[len(T),'triangle']+=1
                    if len(T)>=4 and any(relate(u+(T[-1],))for u in combinations(L,3)):continue
                    stats[len(T),'four']+=1
                    walk(j,T,left-1)
            walk(0,M,q)
        print(n,q,stats,flush=True)
if __name__=='__main__':process((0,16,8,4,2),7)
