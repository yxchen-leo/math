"""Reverse forcing test for order 67, with a local deletion criterion."""
from study10 import *
from functools import lru_cache
from verify69 import eligible,propagate
from itertools import combinations_with_replacement
@cache
def residual(r,c):
    # a vertex t of degree 8+r with c common neighbors of v can
    # survive at most this many losses in N(v) while v is retained.
    return max(0,r-(c-r<=1))
@cache
def places(c):
    rows=set()
    for h in readlinks(8):
        for i,u in enumerate(h):
            if u.bit_count()!=c:continue
            for p in permutations(bits(u)):
                idx=dict(zip(p,range(c)))
                tests=set()
                for W,y,z,b in relations(h,i):
                    Y=idx[y]
                    m=sum(1<<idx[k] for k in bits(u&W))
                    if z<0:tests.add((m,Y,-1,0))
                    elif Y<idx[z]:tests.add((m,Y,idx[z],b))
                short=[]
                for m,y,z,b in sorted(tests):
                    if z<0 and (1<<y,y,-1,b) in tests and m!=1<<y:continue
                    short.append((m,y,z,b))
                rows.add((tuple(h[a].bit_count()for a in p),tuple(short)))
    return tuple(rows)
@cache
def placed(g,x):
    C=tuple(bits(g[x]))
    out=defaultdict(list)
    for d,tests in places(len(C)):
        need=sum(1<<c for c,u in zip(C,d)if u==4)
        arr=tuple((sum(1<<C[j] for j in bits(r)),C[y],-1 if z<0 else C[z],b) for r,y,z,b in tests)
        out[need,arr].append(d)
    return tuple((m,p,tuple(d)) for (m,p),d in out.items())

@lru_cache(100000)
def trip(g,x,y,z):
    return sum(1<<a for a in bits(g[x]) if a not in (y,z))
@lru_cache(100000)
def pair_ok(g,y,z,b,S):
    return possible_color(g,y,z,b,S)
def guard(g,w,details=False,extra=True):
    V=universe(g)
    Z=sum(1<<i for i,x in enumerate(w) if x==0)
    r=tuple(residual(x,t.bit_count()) for x,t in zip(w,g))
    options={}
    for x in bits(Z):
        status={}
        gone={}
        saved=[]
        for need,tests,values in placed(g,x):
            if need&Z:continue
            for t in tests:
                if t not in status:
                    P,y,z,b=t
                    if P not in gone:
                        D=1<<x
                        while True:
                            old=D
                            for a in bits(V&~(D|P)):
                                if (g[a]&D).bit_count()>r[a]:D|=1<<a
                            if D==old:break
                        gone[P]=D
                    D=gone[P]
                    status[t]=odd(g,y,D) if z<0 else (not extra or pair_ok(g,y,z,b,D))
                if not status[t]:break
            else:
                saved.extend(values)
                if not details:break
        if not saved:return None
        options[x]=set(saved)
    return options
def genw(g,k):
    base=[max(0,e.bit_count()-4) for e in g]
    if len(g)==9:base=[b+(b==1) for b in base]
    if len(g)==10:base=[b+(b==2) for b in base]
    if sum(base)>k:return
    for combo in combinations_with_replacement(range(len(g)),k-sum(base)):
        w=tuple(b+combo.count(i)for i,b in enumerate(base))
        if max(w)<=5:yield w
def scan(a,k,cap=0):
    g=all_links()[a]
    n=len(g)
    B=blockers(g)
    c=Counter()
    st=monotonic()
    for w in genw(g,k):
        c['tested']+=1
        if not eligible(g,w):continue
        c['old']+=1
        if guard(g,w) is None:continue
        c['guard']+=1
        if not propagate(g,w,B,{}):continue
        c['base']+=1
        if cap and c['base']>=cap:break
    print(a,n,sum(degree(g)),k,c,round(monotonic()-st,2),flush=True)
if __name__=='__main__':
    import sys
    for a in sys.argv[1:]:
        i,k=a.split(',')
        scan(int(i),int(k),50)
