from make10 import *
@cache
def sub(g,m):
    return restrict(g,list(bits(universe(g)&~m)))
@cache
def cut(g,m):
    if len(g)-m.bit_count()<8:return False
    if len(g)-m.bit_count()==8 and any((g[i]&~m).bit_count()<2 for i in bits(universe(g)&~m)):return False
    return bad(sub(g,m))
@cache
def escapes(g,x):
    return sum(1<<y for y in bits(g[x]) if cut(g,1<<y|1<<x))
@cache
def degree(g):
    return tuple(map(int.bit_count,g))
def stat10():
    L=all_links()
    C=defaultdict(Counter)
    idx=Counter()
    for a,g in enumerate(L):
        n=len(g);t=2*len(edges(g))
        b=sum(hard(g,x)for x in range(n))
        f=sum(escapes(g,x).bit_count() for x in range(n))
        m=sum(bool(relations(g,x)) for x in range(n))
        c=sum(len(relations(g,x)) for x in range(n))
        C[n,t][b,f//2,m]+=1
        for x,r in enumerate(g):
            idx[n,r.bit_count(),hard(g,x),escapes(g,x).bit_count()]+=1
        if t==30 and n==10 and max(degree(g))<=3:
            print('cubic',a,g,b,f,m,c,blockers(g).bit_count(),flush=True)
    print('types',sorted(idx.items()),flush=True)
    for (n,t),v in sorted(C.items()):
        print(n,t,sum(v.values()),'B',min(x[0]for x in v),max(x[0]for x in v),'2cut',max(x[1]for x in v),'none',sum(y for x,y in v.items() if not x[2]),v.most_common(5),flush=True)
if __name__=='__main__':stat10()
