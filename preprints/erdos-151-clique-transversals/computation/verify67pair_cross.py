"""Compare the C pair search with a second, direct subset enumeration."""
from verify67ninepairs import *
from random import Random

def slow(g,X,Y,lim):
    # Independently forbid each choice of retained X and Y using one of
    # the explicitly enumerated independent row sets. No alpha table.
    p,q=len(X),len(Y)
    forced=set()
    for z in range(1<<len(g)):
        if any(z&g[i] for i in bits(z)):continue
        s=6-z.bit_count()
        dx=[i for i in range(p) if not z&X[i]]
        dy=[i for i in range(q) if not z&Y[i]]
        if len(dx)+len(dy)<=s:continue
        for a in range(1,min(s,p)+1):
            b=s+1-a
            if a>len(dx) or b>len(dy):continue
            for u in combinations(dx,a):
                for v in combinations(dy,b):
                    forced.add(sum(1<<(q*i+j)for i in u for j in v))
    available=sum(1<<(q*i+j)for i in range(p) for j in range(q) if not X[i]&Y[j])
    masks=sorted(set(x&available for x in forced),key=int.bit_count)
    if not masks or masks[0]==0:return 0 if not masks else lim+1
    basis=[]
    for m in masks:
        if all(d&~m for d in basis):basis.append(m)
    best=lim+1
    rows=[0]*p
    cols=[0]*q
    def branch(H,allowed,w):
        nonlocal best
        if w>=best:return
        if not H:best=w;return
        t=H[0]&allowed
        while t:
            e=t&-t
            t-=e
            allowed-=e
            i,j=divmod(e.bit_length()-1,q)
            if rows[i]+X[i].bit_count()>=5 or cols[j]+Y[j].bit_count()>=5:continue
            rows[i]+=1
            cols[j]+=1
            branch([m for m in H if not m&e],allowed,w+int(rows[i]>1))
            rows[i]-=1
            cols[j]-=1
    branch(basis,available,0)
    return best

def main():
    rand=Random(15167)
    S=Counter()
    for line in Path('verify67ninepairs.txt').read_text('utf-8-sig').splitlines():
        if not line.startswith(('8 ','9 ')):continue
        from ast import literal_eval
        a,b,tail=line[2:].split(') ',2)
        g=literal_eval(a+')')
        v=literal_eval(b+')')
        r=int(tail.split()[0])
        c=costs(g,4)
        xs=cols(g,5,c[4]+r//3)
        for t in set(v):
            ys=cols(g,t,c[t-1]+min(r,1))
            for _ in range(24):
                X=rand.choice(xs)[1]
                Y=rand.choice(ys)[1]
                lim=rand.choice((4,5))
                a=min(lim+1,mr(g,X,[Y],lim)[0])
                b=slow(g,X,Y,lim)
                assert a==b,(g,X,Y,a,b)
                S[t,a]+=1
        print('checked',len(g),v,sum(S.values()),flush=True)
    print('total',sum(S.values()),sorted(S.items()),flush=True)
    assert sum(S.values())==792
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions.")
    main()

