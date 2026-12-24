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
    out=[];legal={}
    for i,j in combinations(A,2):
        c=0;legal[i,j]=[]
        for M in pairmat(g,it[i],it[j]):
            if allowed(i,j,M) and allowed(j,i,tr(M)):c+=1;legal[i,j].append(M)
        out.append(c)
    if 0 in out:return True
    h={i:tuple(3-t.bit_count() for t in it[i])for i in A}
    def load(m):return tuple(max(0,t.bit_count()-1)for t in m)
    edges={}
    def fill(start):
        if start==len(L):return dict(edges)
        i,j=L[start]
        for a in legal[i,j]:
            b=tr(a)
            if any(any(x&w and y&z for x,p in zip(a,edges[i,k]) for w,y in zip([1<<t for t in range(4)],edges[j,k]) for z in [p])for k in A if (i,k) in edges and (j,k) in edges):continue
            E,D=h[i],h[j]
            h[i]=sub(E,load(a));h[j]=sub(D,load(b))
            if min(h[i]+h[j])>=0:
                edges[i,j]=a;edges[j,i]=b
                r=fill(start+1)
                if r:return r
                del edges[i,j];del edges[j,i]
            h[i]=E;h[j]=D
    L=sorted(legal,key=lambda x:len(legal[x]))
    r=fill(0)
    print('survives',g,A,bool(r),h)
    return not r
if __name__=='__main__':
    import ast
    G=[(0,16,8,4,2),(16,16,8,4,3)]
    n=0
    for l in open('joint397.log'):
        if l.startswith('sample'):
            a=ast.literal_eval(l[7:].split(' 5 0')[0])
            check(G[n//4],a);n+=1
