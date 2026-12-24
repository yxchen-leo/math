"""Explore packing capacities at the sharp row bounds."""
from links import bits
from functools import cache
from collections import Counter
from time import monotonic
import json,sys

def alphatable(g):
    n=len(g);F=(1<<n)-1
    v=[0]*(1<<n)
    for i in range(1,F+1):
        b=i.bit_length()-1
        a=i^(1<<b)
        v[i]=max(v[a],1+v[a&~g[b]])
    return v

def enumeratecolumns(g,r,t,maxE,degs=None):
    n=len(g);F=(1<<n)-1
    v=alphatable(g)
    opts=[i for i,a in enumerate(v) if i.bit_count()==a and a<=r and v[F^i]<=r]
    opts.sort(key=int.bit_count,reverse=True)
    # Pairwise intersections of distinct columns are permitted.
    d=list(map(int.bit_count,g)) if degs is None else degs
    rooms=[r+1-i for i in d]
    ids={m:tuple(bits(m)) for m in opts}
    z=[0]*n
    low=2*n-t if t==r+1 else 0

    def walk(start,used,cover,bags,cols):
        if len(cols)==t:
            yield tuple(max(0,j-1) for j in z),cols
            return
        k=t-len(cols)
        for j in range(start,len(opts)):
            m=opts[j]
            if m.bit_count()*k+used+cover.bit_count()<low:break
            new=used+(cover&m).bit_count()
            if new>maxE:continue
            if any(z[i]>=rooms[i] for i in ids[m]):continue
            if v[F&~(cover|m)]>r-len(cols):continue
            if any(v[a&~m]+cnt>r for a,cnt in reversed(bags)):continue
            for i in ids[m]:z[i]+=1
            yield from walk(j,new,cover|m,bags+[(a&~m,cnt+1) for a,cnt in bags],cols+(m,))
            for i in ids[m]:z[i]-=1
    yield from walk(0,0,0,[(F,0)],())

def maximal(g,r,target,rates,degs=None,extra=False):
    n=len(g)
    if degs is None:degs=list(map(int.bit_count,g))
    room=tuple(r-x for x in degs)
    # With a baseline of 3 points for r=4, reach target via 4s (worth 1) and 5s (3).
    cap=sum(room)
    base=13-r
    costs=tuple(rates[r-1:r+1])
    good=[(a,b) for b in range(base+1) for a in [max(0,target-3*b)]
          if a*costs[0]+b*costs[1]<=cap and a+b<=base]
    if not good:return False
    ready=[{},{}]
    for j in (1,0):
        if costs[j]==0:
            ready[j][tuple(0 for _ in range(n))]=[]
            continue
        bound=max([cap-a*costs[0]-b*costs[1]+costs[j] for a,b in good if (a,b)[j]] or [-1])
        if bound<0:continue
        for row,cols in enumeratecolumns(g,r,r+j,bound,degs):
            ready[j].setdefault(row,[]).append(cols)
        if extra:print('patterns',j,len(ready[j]),sum(map(len,ready[j].values())),flush=True)

    # The sorted lists have minimal vectors first.
    patterns=[]
    for z in ready:
        small=[]
        for item in sorted(z,key=sum):
            if all(any(a<x for a,x in zip(item,m)) for m in small):small.append(item)
        patterns.append(small)
    @cache
    def fit(left,a,b,start):
        if a==b==0:return ()
        if a*costs[0]+b*costs[1]>sum(left):return None
        j=int(b>0)
        for i in range(start,len(patterns[j])):
            h=patterns[j][i]
            if any(x>y for x,y in zip(h,left)):continue
            new=tuple(y-x for x,y in zip(h,left))
            tail=fit(new,a-(j==0),b-j,i if b!=1 else 0)
            if tail is not None:return ((j,h),)+tail
        return None
    for a,b in good:
        z=fit(room,a,b,0)
        if z is not None:return a,b,z
    return False

def screen(n):
    start=monotonic()
    w=Counter()
    with open('packs68_%d.jsonl'%n,'w') as f:
        for i,row in enumerate(map(json.loads,open('room4_%d.jsonl'%n))):
            g,d,c,s,a=row
            if s<388:continue
            zz=None
            for p in range(s,387,-1):
                z=maximal(tuple(g),4,p-337-4*n,c)
                if z:
                    zz=(p,z[:2])
                    break
            w[zz]+=1
            print(json.dumps((g,d,c,s,zz)),file=f,flush=True)
            if zz:print(n,i,d,c,s,zz,round(monotonic()-start),flush=True)
    print('finished',n,w,round(monotonic()-start),flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:screen(int(a))
