from pair67 import *
@cache
def good_columns(g,t,limit):
    F=(1<<len(g))-1
    col=defaultdict(list)
    for v,W in enumeratecolumns(g,3,t,limit):
        col[v,F^union(W)].append(W)
    out={}
    for (v,z),L in sorted(col.items(),key=lambda x:(sum(x[0][0]),-x[0][1].bit_count())):
        if any(z&~q==0 and all(a>=b for a,b in zip(v,w))for w,q in out):continue
        out[v,z]=L
    return out

def dom(g,b):
    return union(g[i] for i in bits(b))
def room3(g,minp=395):
    m=len(g);F=(1<<m)-1
    lo=max(0,m-4)
    room=tuple(3-x.bit_count() for x in g)
    C=costs(g,3)
    poss=[]
    for a in range(11):
        for b in range(11-a):
            score=304+4*m+a*8+b*6+(10-a-b)*5
            if score<minp or a*C[3]+b*C[2]>sum(room):continue
            poss.append((score,a,b,10-a-b))
    if not poss:return []
    lim=[max([sum(room)-a*C[3]-b*C[2]+C[j] for _,a,b,k in poss if (a,b)[3-j]] or [-1]) for j in (2,3)]
    tables=[tuple(sorted(good_columns(g,j+3,lim[j]),key=lambda t:sum(t[0]))) if lim[j]>=0 else () for j in range(2)]
    Bs=[i for i,n in independent_rows(g)if n<=3]
    @lru_cache(100000)
    def solve(a,b,unseen,two,caps,start):
        if a*C[3]+b*C[2]>sum(caps):return None
        if not a and not b:
            need=F&~two&~sum(1<<i for i,x in enumerate(caps) if x)
            if any(need&~dom(g,B)==0 for B in Bs):return ()
            return None
        for i in range(start,len(tables[int(a>0)])):
            u,z=tables[int(a>0)][i]
            if any(c>p for c,p in zip(u,caps)):continue
            res=solve(a-int(a>0),b-int(a==0),unseen|z,two|(unseen&z),
                      tuple(x-y for x,y in zip(caps,u)),0 if a==1 else i)
            if res is not None:return ((u,z),)+res
        return None
    R=[]
    for p,a,b,h in sorted(poss,reverse=True):
        r=solve(a,b,F if h else 0,F if h>=2 else 0,room,0)
        if r is not None:R.append((p,a,b))
    return R
def scan(P=396):
    for m in range(3,9):
        for g in small_graphs(m,3):
            R=room3(g,P)
            if R:
                print(m,g,sum(map(int.bit_count,g)),R,flush=True)

if __name__=='__main__':scan(396)
