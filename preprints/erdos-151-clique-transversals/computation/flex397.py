from verify67tenrows import *
def check(g,it):
    A=[i for i,X in enumerate(it)if fit(g,X,it[:i]+it[i+1:])]
    assert len(A)==5
    def allowed(i,j,u):
        rem=[tuple(3-t.bit_count()-max(0,v.bit_count()-1) for t,v in zip(it[i],u))]
        for k in range(7):
            if k in [i,j]:continue
            nxt=set()
            for p in rem:
                for w in pairload(g,it[i],it[k]):
                    z=sub(p,w)
                    if min(z)>=0:nxt.add(z)
            rem=nxt
        return bool(rem)
    def tr(v):return tuple(sum((r>>i&1)<<j for j,r in enumerate(v))for i in range(4))
    out=[]
    for i,j in combinations(A,2):
        c=0
        for M in pairmat(g,it[i],it[j]):
            if allowed(i,j,M) and allowed(j,i,tr(M)):c+=1
        out.append(c)
    print(g,A,out)
    return 0 in out
if __name__=='__main__':
    import ast
    G=[(0,16,8,4,2),(16,16,8,4,3)]
    n=0
    for l in open('joint397.log'):
        if l.startswith('sample'):
            a=ast.literal_eval(l[7:].split(' 5 0')[0])
            check(G[n//4],a);n+=1
