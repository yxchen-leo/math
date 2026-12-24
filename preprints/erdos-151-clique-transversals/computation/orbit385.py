from trip385 import *
@cache
def sym(g):
    d=tuple(x.bit_count()for x in g)
    V=[]
    def rec(A,U):
        i=len(A)
        if i==len(g):
            M=[0]
            for a in A:M+=[k|(1<<a) for k in M]
            V.append(M)
            return
        for j in bits(U):
            if d[i]!=d[j]or any((g[z]>>i&1)!=(g[a]>>j&1)for z,a in enumerate(A)):continue
            rec(A+[j],U^(1<<j))
    rec([], (1<<len(g))-1)
    return V
def orbit(g,X):return set(tuple(sorted((t[x] for x in X),reverse=True))for t in sym(g))
def testX(g,C,X,v,r,x,dep=2):
    m=len(g)
    z=covers(X,m)
    e=sum(z)-C[4]
    W=20-sum(map(int.bit_count,X))
    if e>x or e>r or W<0:return False
    for d in (1,2,3,4,5)[:dep]:
        if not good(g,C,X,v,r,x,d,startt=4):return False
    return True
def check(m,a,b,goal=385,depth=2,extra=0):
    started=monotonic();D=Counter()
    for i,(j,g,d,C,V)in enumerate(map(json.loads,open(f'row{m}-{goal}-0.jsonl'))):
        if i<a or i>=b:continue
        g=tuple(g);V=[(tuple(v),s,r,x)for v,(s,r,x)in V if s==goal and 5 in v]
        if not V:continue
        q=max(x//v.count(5)for v,s,r,x in V)+extra
        A=Counter();goodX=defaultdict(set)
        seen=set()
        for z,X in increase(g,C,goal,q):
            X=tuple(sorted(X,reverse=True))
            if X in seen or max(map(int.bit_count,X))>4: continue
            Y=orbit(g,X);seen.update(Y)
            e=sum(z)-C[4]
            for v,s,r,x in V:
                if e>x or e>x//v.count(5)+extra:continue
                A['in']+=len(Y);A['checks']+=1
                if testX(g,C,X,v,r,x,depth):
                    goodX[v].update(Y)
                    A['out']+=len(Y)
        if goodX:
            with open(f'orb{m}-{a}-{goal}-{depth}-{extra}.jsonl','a')as f:
                print(json.dumps([i,j,g,C,[[v,r,x,sorted(goodX[v])]for v,s,r,x in V if goodX[v]]]),file=f)
        D+=A
        if i%5==0 or goodX:print(i,j,A,D,round(monotonic()-started,1),flush=True)
        coltab.cache_clear();tab.cache_clear();sym.cache_clear()
    print('done',m,D,round(monotonic()-started,1))
if __name__=='__main__':
    for s in sys.argv[1:]:check(*map(int,s.split(',')))
