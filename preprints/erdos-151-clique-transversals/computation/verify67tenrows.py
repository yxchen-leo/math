"""Order 67, degree ten. Check the cases with 5 or 6 rows.
Keep Python assertions on. See 67点十度.md for the counting argument.
"""
from verify68rows import *

from itertools import product
@cache
def independent_rows(g):
    A=alphatable(g)
    return [(i,t) for i,t in enumerate(A) if t==i.bit_count()]
def union(z):
    r=0
    for t in z:r|=t
    return r
def prep(g,X,Y):
    # X, Y: 4 rows each, column incidence masks in g.
    # A 4x4 edge matrix XY must make alpha(g+X+Y)<=5.
    cond=[0]*16
    for rows,r in independent_rows(g):
        a=sum(1<<k for k,u in enumerate(X) if not u&rows)
        b=sum(1<<k for k,u in enumerate(Y) if not u&rows)
        for i in range(16):
            if i&~a:continue
            q=r+i.bit_count()+b.bit_count()-5
            if q>0:cond[i]|=sum(1<<t for t in range(16)if (t&b).bit_count()<q)
    return cond

def pairmat(g,X,Y):
    cond=prep(g,X,Y)
    allowed=[sorted([m for m in range(16) if not (cond[1<<x]>>m&1)
                      and m.bit_count()<=4-X[x].bit_count()
                      and all(not X[x]&Y[y]for y in bits(m))],key=int.bit_count) for x in range(4)]
    XtoY=[0]*16
    def go(i,L):
        if i==4:
            yield tuple(XtoY[1<<i]for i in range(4))
            return
        many=1<<i
        for m in allowed[i]:
            new=[a+(m>>k&1)for k,a in enumerate(L)]
            if any(a+Y[k].bit_count()>4 for k,a in enumerate(new)):continue
            for z in range(many):
                M=z|many
                XtoY[M]=v=XtoY[z]|m
                if (cond[M]>>v)&1:break
            else:
                yield from go(i+1,new)
    yield from go(0,[0]*4)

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

@lru_cache(20000)
def pairload(g,X,Y):
    def load(M):return tuple(max(0,m.bit_count()-1)for m in M)
    rs=set(load(M)for M in pairmat(g,X,Y))
    return low(rs)
def low(S):
    R=[]
    for u in sorted(S,key=sum):
        if not any(all(a>=b for a,b in zip(u,z))for z in R):R.append(u)
    return tuple(R)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
@lru_cache(50000)
def fit(g,X,items):
    r=tuple(3-v.bit_count()for v in X)
    opt=[(0,)*4]
    for Y in items:
        loads=pairload(g,X,Y)
        if not loads:return False
        nexts=set()
        for a in opt:
            for w in loads:
                i=add(a,w)
                if min(sub(r,i))>=0:nexts.add(i)
        if not nexts:return False
        opt=low(nexts)
    return True

@cache
def added(g,h):
    """Extra hits via supported edges to full groups, if b=7."""
    m=len(g);F=(1<<m)-1
    U=good_columns(g,3,sum(h))
    S={(h,0,0)}
    for _ in range(3):
        P=set()
        for cap,a,b in S:
            for e,Q in U:
                u=sub(cap,e)
                if min(u)>=0:P.add((u,a|Q,b|(a&Q)))
        S=P
    top=-1
    for cap,a,b in S:
        for t,n in independent_rows(g):
            if n>3:continue
            q=F&~(dom(g,t)|b)
            if all(cap[i]for i in bits(q)):
                top=max(top,sum(cap)-q.bit_count())
    return top

def verify(g,b):
    T=monotonic()
    m=len(g)
    caps=tuple(3-v.bit_count() for v in g)
    limit=sum(caps)
    if b==7:
        # Upper bound obtained using just the triples and v insertion.
        possible=[sum(caps)-sum(h)+added(g,h) for h in product(*(range(x+1)for x in caps))
                 if sum(h)<=sum(caps)-7 and added(g,h)>=0]
        limit=max(possible)
    all4=sorted((sum(z),z,c)for z,c in enumeratecolumns(g,3,4,limit-(b-1)*(m-4)))
    stats=Counter()
    def rec(ls,cap,start,k):
        n=b-len(ls)
        if n==0:
            delta=added(g,cap) if b==7 else sum(cap)
            if delta<0:
                stats['missed']+=1
                return
            it=tuple(all4[i][-1]for i in ls)
            count=sum(fit(g,X,it[:j]+it[j+1:])for j,X in enumerate(it))
            stats[count,delta]+=1
            assert count+delta<4,(g,b,it,cap,count,delta)
            return
        for i in range(start,len(all4)):
            c,z,W=all4[i]
            if c*n>k:break
            h=sub(cap,z)
            if min(h)<0:continue
            rec(ls+(i,),h,i,k-c)
    rec((),caps,0,limit)
    print('row test',g,b,limit,len(all4),sum(stats.values()),stats,round(monotonic()-T,2),flush=True)

def main():
    if not __debug__:raise RuntimeError('Keep assertions on')
    G5=((0,16,8,4,2),(16,16,8,4,3))
    G6=(32,16,8,4,2,1)
    T=monotonic()
    for m in range(4,9):
        cnt=0
        for g in small_graphs(m,3):
            opts=room3(g,398)
            if not opts:continue
            cnt+=1
            if m==4:
                assert max(opts)[0]<=400
                continue
            print('rows',m,g,opts,flush=True)
            if m==5:
                assert g in G5 and all(b==8 or (b,c)==(7,3) for p,b,c in opts)
            else:
                assert m==6 and g==G6 and opts==[(398,6,2)]
        print(m,'graphs',len(small_graphs(m,3)),'first pass',cnt,round(monotonic()-T,2),flush=True)
    for g in G5:
        for b in (7,8):verify(g,b)
    verify(G6,6)
    print('complete',round(monotonic()-T,2))

if __name__=='__main__':main()
