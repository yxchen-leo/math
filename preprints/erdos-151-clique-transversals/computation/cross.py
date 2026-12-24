from slack import *

def subs(X):
    for i in range(1<<len(X)):
        a=[X[j] for j in bits(i)]
        yield (i,a,mask_or(a))

def mask_or(L):
    z=0
    for m in L:z|=m
    return z

def tests(g):
    n=len(g)
    ind=[i for i in range(1<<n) if independent(g,i)]
    val=[max(i.bit_count() for i in ind if not m&i) for m in range(1<<n)]
    fam=list(fits(g,4))
    data={X:list(subs(X)) for X in fam}
    def cross(X,Y):
        share=[(i,j) for i in range(4) for j in range(4) if X[i]==Y[j]]
        distinct=True
        for i,a,u in data[X]:
            for j,b,v in data[Y]:
                need=i.bit_count()+j.bit_count()+val[u|v]-5
                if need<=0:continue
                if not all(x&y for x in a for y in b):continue
                if need>=2:return (-1,())
                distinct=False
                share=[(r,s) for r,s in share if (i>>r)&1 and (j>>s)&1]
                if not share:return (-1,())
        return (int(distinct),share)
    return fam,cross

def check(g):
    F,cross=tests(g)
    n=len(F)
    cost=Counter(sum(x.bit_count() for x in X) for X in F)
    print('start',g,n,cost,flush=True)
    if n>500:return
    H = [0]*n
    H2= [0]*n
    for i in range(n):
        for j in range(i+1):
            c,s=cross(F[i],F[j])
            if c>=0:
                H2[i]|=1<<j
                H2[j]|=1<<i
            if c>0:
                H[i]|=1<<j
                H[j]|=1<<i
    def largest(adj):
        best=[]
        def rec(P,cl):
            nonlocal best
            if len(cl)>len(best):best=cl
            while P and P.bit_count()+len(cl)>len(best) and len(best)<10:
                x=next(bits(P))
                P^=1<<x
                rec(P&adj[x], cl+[x])
        rec((1<<n)-1,[])
        return best
    for adj in (H,H2):
        print(sum(a.bit_count() for a in adj),sum((a>>i)&1 for i,a in enumerate(adj)),
              'max',largest(adj))
if __name__=='__main__':
    for n in sys.argv[1:] or ['8','7']:
        for g in small(int(n)):
            if max3(g):check(g)

