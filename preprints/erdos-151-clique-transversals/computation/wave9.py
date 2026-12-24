from infect9 import *
from stars import incompatible
@cache
def laws(g):
    B=blocked(g)
    es=pairs(g);e=len(es)
    out=[set() for i in g]
    for j,(x,y) in enumerate(es):
        for k,(a,b) in enumerate(es):
            if k==j:continue
            M=col(e,j,0)^col(e,k,0)
            if M&B and B&~M:continue
            W=(1<<x)|(1<<y)|(1<<a)|(1<<b)
            for s,t in [(x,y),(y,x)]:
                if s not in (a,b):out[s].add((W,t,-1,0))
                else:out[s].add((W,t,a+b-s,int(bool(M&B))))
    return tuple(tuple(sorted(L)) for L in out)
@cache
def can(h,r,t,d,S):
    assert not (S>>r&1)
    if t<0:return odd(h,r,S)
    assert not S>>t&1
    if not ((reach(h,r,S)>>t&1) or (odd(h,r,S) and odd(h,t,S))):return False
    order=(r,t)+tuple(bits(((1<<len(h))-1)&~(S|(1<<r)|(1<<t))))
    H=minor(h,0,order)
    K=6 if d else 9
    return any(a and a&~K==0 for a in restricted(H,2))
@cache
def survive(c,r,a):
    # At y in L_v, given d_Lv(y)=c, exactly r of its neighbors in
    # W incl x, and c_xy=a, can a common neighbor of x,y survive?
    for g in ALL:
        for i,s in enumerate(g):
            if s.bit_count()!=c:continue
            for x in bits(s):
                if g[x].bit_count()!=a:continue
                for other in combinations(bits(s^(1<<x)),r-1):
                    W=(1<<x)+sum(1<<u for u in other)
                    if g[x]&~reach(g,i,W)&~W:return True
    return False
@cache
def survive_mask(c,r):
    return sum(1<<a for a in range(2,5) if survive(c,r,a))
@cache
def passes(h,i,p,y,z,d,W,D,cond):
    removed=1<<i
    for t in bits(D):
        a=p[t]
        removed|=1<<a
        for e in bits(h[a]&~h[i]&~(1<<i)):
            if h[e].bit_count()<3 or not(cond[t]>>h[a].bit_count()&1):removed|=1<<e
    fixed=sum(1<<p[z] for z in bits(W))
    while True:
        old=removed
        for a,w in enumerate(h):
            if not (removed|fixed)>>a&1 and (w&removed).bit_count()>=2:removed|=1<<a
        if old==removed:break
    return can(h,p[y],p[z] if z>=0 else -1,d,removed)
@cache
def condensed(g,W,x):
    T=list(bits(g[x]))
    return sum(((W>>i)&1)<<j for j,i in enumerate(T))
@cache
def cones(g,W):
    Z=((1<<len(g))-1)^W
    L=[]
    while Z:
        a=Z.bit_length()-1
        p=reach(g,a,W)
        Z&=~p;L.append(p)
    return L
def test2(g,hard,x):
    T=list(bits(g[x]))
    for W,y,z,d in laws(g)[x]:
        D=sum(C for C in cones(g,W) if C&~hard)
        cond=tuple(survive_mask(g[a].bit_count(),(g[a]&W).bit_count()) if D>>a&1 else 0 for a in T)
        yield T.index(y),(-1 if z<0 else T.index(z)),d,condensed(g,W,x),condensed(g,D,x),cond
@cache
def cut2(n,t,hard,checks):
    return tuple((h,i,p) for h,i,p in avail(n,t,hard) if all(passes(h,i,p,*c) for c in checks))
def possible(g,H,x):
    return cut2(len(g),g[x].bit_count(),(H>>x)&1,tuple(test2(g,H,x)))
def quick(g,H):
    return all(possible(g,H,x) for x in range(len(g)))
@cache
def masks(g):
    return [m for m in range(1<<len(g)) if quick(g,m)]
def main():
    start=monotonic()
    print('separators',{(i,j):list(bits(survive_mask(i,j)))for i in range(2,5) for j in range(1,i+1)})
    for j,g in enumerate(ALL):
        n=len(g)
        c=Counter(m.bit_count()for m in masks(g))
        print(j,sum(map(int.bit_count,g)),sum(touch(g,i)[0]for i in range(n)),min(c or [99]),sum(c.values()),c[0],c[1],c[2],round(monotonic()-start,1),flush=True)
if __name__=='__main__':main()
