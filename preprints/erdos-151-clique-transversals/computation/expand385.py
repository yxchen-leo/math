from fast385 import *
def extend(g,C,bound):
    n=len(g);F=(1<<n)-1
    @cache
    def steps(x,left):
        U=F^x
        for i in bits(x):U&=~g[i]
        z=U
        W=[]
        while z:
            if z.bit_count()<=left and (z|x).bit_count()<=4 and all(g[i]&z for i in bits(z)):
                W.append(z)
            z=(z-1)&U
        return W
    def gen(X,rem,start,c):
        yield X
        if rem<2:return
        for i in range(start,5):
            for z in steps(X[i],rem):
                if any(c[j]+g[j].bit_count()>=4 for j in bits(z)):continue
                R=tuple(c[j]+(z>>j&1)for j in range(n))
                yield from gen((*X[:i],X[i]|z,*X[i+1:]),rem-z.bit_count(),i+1,R)
    for e in range(bound+1):
        for c,X in coltab(g,5,C[4]+e):
            yield from gen(X,bound-e,0,c)
def check9():
    D=Counter();start=monotonic()
    for i,(j,g,d,C,V)in enumerate(map(json.loads,open('row9-386-0.jsonl'))):
        G=tuple(g);V=[(v,r,x) for v,(s,r,x) in V if s==386 and x>x//v.count(5)+1]
        if not V:continue
        mx=max(x for v,r,x in V)
        seen=set();A=Counter()
        for X in extend(G,C,mx):
            X=tuple(sorted(X,reverse=True))
            e=sum(map(int.bit_count,X))-9-C[4]
            if e<2 or X in seen:continue
            Y=orbit(G,X);seen.update(Y)
            for v,r,x in V:
                if not x//v.count(5)+1<e<=x:continue
                A[0]+=len(Y)
                if tight(G,C,X,v,r,x,5,9,False,4):
                    A[1]+=len(Y)
                    if A[1]<6:print('pass',j,v,r,x,X,flush=True)
        D+=A
        if A:print('case',j,A,D,round(monotonic()-start,1),flush=True)
        coltab.cache_clear();sym.cache_clear();raw.cache_clear();coversB.cache_clear()
    print('done',D)
if __name__=='__main__':check9()
