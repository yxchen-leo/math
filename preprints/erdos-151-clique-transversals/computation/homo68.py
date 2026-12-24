"""Row graphs with all edges among contacts incompatible."""
from verify68rows import *
from verify68high import canonical,independent,free_exists,combinations
import json,sys

def enlarge(g,m):
    n=len(g)
    return tuple(t | ((m>>i&1)<<n) for i,t in enumerate(g))+(m,)

def arms(g,r):
    n=len(g)
    deg=list(map(int.bit_count,g))
    must=sum(1<<i for i,v in enumerate(deg) if v<n-[0,2,5,8][r-1])
    opts=[i for i,v in enumerate(deg)if v<r and not(must>>i&1)]
    out=[]
    for k in range(max(0,n-[0,2,5,8][r-1]-must.bit_count()),r+1-must.bit_count()):
        for more in combinations(opts,k):
            b=must|sum(1<<i for i in more)
            if any(not independent(g,g[i]&b)for i in bits(b)):continue
            if not free_exists(enlarge(g,b),r):out.append(b)
    return out

def compatible(g,k,r):
    n=len(g)
    # Contacts have the top k indices.
    U=(1<<n)-(1<<(n-k))
    H=[sum(1<<j for j in bits(a) if not g[j]&a or (i>=n-k and j>=n-k))for i,a in enumerate(g)]
    def has(S,T,e):
        if e==1:return bool(T)
        while T.bit_count()>=e:
            x=T.bit_length()-1
            T^=1<<x
            W=T&~H[x]
            for j in bits(g[x]&S):W&=~g[j]
            if has(S|1<<x,W,e-1):return True
        return False
    return not has(0,(1<<n)-1,r+1)
def pairedrows(g,r):
    n=len(g)
    m=n+2
    arms0=sorted([t for t in arms(g,r) if 0<t.bit_count()<r],key=int.bit_count)
    for a,b in combinations_with_replacement(arms0,2):
        if not a&b or not independent(g,a&b):continue
        r1=tuple(u.bit_count()+((a|b)>>j&1)for j,u in enumerate(g))+(1+a.bit_count(),1+b.bit_count())
        L=enlarge(enlarge(g,a),b|(1<<n))
        if compatible(L,2,r):yield L,list(r1)
def test(r,n):
    start=monotonic()
    freq=Counter();raw=Counter();seen=set();z=0
    save=[]
    for p in small_graphs(n-2,r):
        for G,d in pairedrows(p,r):
            D=sum(d)
            freq[D]+=1
            if n==8 or (n==9 and D>20) or (n==10 and D>30):continue
            # Keep when a crude knapsack could reach 390
            c=(0,0,0,max(0,n-max(8,5+max(map(int.bit_count,G)))),n-5)
            if 274+4*n+cap(r,c,4*n-D)[0]<390:continue
            key=canonical(G)
            # eff degrees read from markers, not the graph alone
            if key in seen:continue
            seen.add(key)
            c=costs(G,r,rows=d)
            sc=274+4*n+cap(r,c,4*n-D)[0]
            raw[sc]+=1
            if sc<390:continue
            Z=maximal(G,r,390-337-4*n,c,d)
            if not Z:continue
            save.append((G,d,c,sc,Z[0:2]))
    print(n,'generated',sum(freq.values()), sorted(freq.items())[:5],'distinct',len(seen),raw,'left',len(save),round(monotonic()-start,2),flush=True)
    json.dump(save,open('compatible%d.json'%n,'w'))
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):test(4,n)

