from equal10 import *
def check(g,dc=1):
    n=len(g);l=degree(g)
    # cut conditions with no singleton
    cap=tuple(dc if i==2 else 3 for i in l)
    req=[]
    for F,w,b,s,p in cuts(g):
        cc=[]
        for n2 in range(2,len(F)+1):
            for E in combinations(F,n2):
                D=cover(E)
                h=sum(cap[i] for i in bits(D))-6*(n2-1)
                cost=sum((1-(l[i]==2)) for i in bits(D))
                if cost>6*(n2-1):continue
                cc.append((D,h))
        if not cc:return 70
        v=min(x[1] for x in cc)
        if v>0:req.append((w,v))
    fs={0:0}
    for w,t in req:
        if not dc:w&=sum(1<<i for i in range(n)if l[i]>=3)
        for a,b in list(fs.items()):
            if not a&w:fs[a|w]=max(fs.get(a|w,0),b+t)
    return max(fs.values())
def run2():
    L=all_links()
    for base in (0,1):
        G=Counter()
        C=Counter()
        N=0
        for a,g in enumerate(L):
            if sum(degree(g))!=3*len(g):continue
            q=Q(g)
            e=sum(3-v if d>=3 else base*(1-v) for d,v in zip(degree(g),q))
            f=check(g,base)
            G[e,f]+=1;C[e>=f,sum(int(x==2) for x in degree(g))]+=1
            if e>=f and N<12:
                print(a,degree(g),q,e,f,flush=True)
            N+=int(e>=f)
        print(base,N,G,C,flush=True)
if __name__=='__main__':run2()
