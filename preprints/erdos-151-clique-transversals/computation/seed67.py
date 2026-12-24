from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from links import bits,independent,canonical,graphs,bad
from time import monotonic
def activate(g,w,deep=False,detail=0):
    n=len(g)
    F=(1<<n)-1
    ok=sum(1<<i for i,z in enumerate(g) if z.bit_count()>=w[i]+2)
    threshold=tuple(min(w[i]+1,t.bit_count()-(t.bit_count()<=w[i]+1 and t.bit_count()>=w[i])) for i,t in enumerate(g))
    # Correct the second expression when d=w+1: one loss improves the threshold
    threshold=tuple(min(t.bit_count(),w[i]+1-int(t.bit_count()<=w[i]+1))for i,t in enumerate(g))
    def run(roots,payments):
        rem=F^roots
        while rem:
            old=rem
            for i in bits(rem):
                if (g[i]&~(rem|roots)).bit_count()+payments.count(i)>=threshold[i]:rem^=1<<i
            if rem==old:break
        return rem==0
    for i in bits(ok):
        for y in bits(g[i]):
            if run(1<<i,(y,)):return (i,y)
    for k in range(2,1+(n if deep else 2)):
        for S in combinations(bits(ok),k):
            roots=sum(1<<i for i in S)
            if not independent(g,roots):continue
            for A in product(*(tuple(bits(g[i]))for i in S)):
                if run(roots,A):return S,A
    return None
def allw(g,k,limit=5):
    lower=[max(0,j.bit_count()-4)for j in g]
    if sum(lower)>k:return
    for a in combinations_with_replacement(range(len(g)),k-sum(lower)):
        w=tuple(b+a.count(i)for i,b in enumerate(lower))
        if max(w)<=limit:yield w

def order(n,t,K,D=None,limit=0):
    seen=set();T=monotonic()
    for d in list(D or range(max(3,(t+n-1)//n),min(n-4,4+K)+1)):
        a=n-d-1
        for y in graphs(a):
            e=sum(u.bit_count()for u in y)//2
            lo=t//2-d-e
            if e<2 or lo<d or lo>(d-1)*d:continue
            base=[u.bit_count() for u in y]
            if max(base)>d:continue
            opts=[m for m in range(1,1<<a) if m.bit_count()<d and independent(y,m)]
            opts.sort(key=int.bit_count)
            size=list(map(int.bit_count,opts))
            room=[d-x for x in base]
            demand=sum(max(0,2-x)for x in base)
            P=[]
            def pick(k,start,q,delta,needs):
                if k==0:
                    if q or needs:return
                    g=tuple(y[i]+sum(((v>>i)&1)<<(a+j) for j,v in enumerate(P)) for i in range(a))+tuple(v+(1<<(n-1)) for v in P)+(((1<<d)-1)<<a,)
                    z=canonical(g)
                    if z in seen:return
                    seen.add(z)
                    yield z;return
                for j in range(start,len(opts)):
                    m=opts[j];s=size[j]
                    if s*k>q:break
                    if s+size[-1]*(k-1)<q:continue
                    z=delta+max(0,s-3)
                    sub=needs
                    for i in bits(m):
                        if not room[i]:break
                        if room[i]<=d-4:z+=1
                        if room[i]>d-2:sub-=1
                    else:
                        if z>K or q-s<sub:continue
                        for i in bits(m):room[i]-=1
                        P.append(m)
                        yield from pick(k-1,j,q-s,z,sub)
                        P.pop()
                        for i in bits(m):room[i]+=1
            delta=max(0,d-4)+sum(max(0,b-4)for b in base)
            if delta<=K:
                yield from pick(d,0,lo,delta,demand)
                if limit and len(seen)>=limit:return
        print('root',d,len(seen),round(monotonic()-T,1),flush=True)
def scan(n,t,k,cap=12):
    C=Counter()
    T=monotonic()
    for g in order(n,t,k):
        C['graphs']+=1
        for w in allw(g,k):
            C['tested']+=1
            if activate(g,w):continue
            C['long']+=1
            if activate(g,w,True):continue
            C['fail']+=1
            if not bad(g):continue
            C['open']+=1
            print('alive',g,w,C,flush=True)
            if cap and C['open']>=cap:return
        if C['graphs']%5000==0:print('progress',C,round(monotonic()-T,1),flush=True)
    print('done',n,t,k,C,round(monotonic()-T,1),flush=True)
if __name__=='__main__':
    import sys
    scan(*map(int,sys.argv[1:]))
