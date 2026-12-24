"""An obstruction to restoring all spokes of a nine-vertex link.
State words are indexed by the fourteen edge colors (bit 1 is red).
Every test here is monotone in the upper bound on the remaining order.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, combinations
from collections import Counter

def bits(u):
    while u:
        a=u&-u
        yield a.bit_length()-1
        u-=a

def edges(g):
    return [(i,j) for i,row in enumerate(g) for j in bits(row) if j>i]

def weights(n,k):
    for w in combinations_with_replacement(range(n),k):
        yield tuple(w.count(i) for i in range(n))

@lru_cache(None)
def word(e):
    return (1 << (1<<e))-1

@lru_cache(None)
def blue(e,i):
    return word(e)//(1+(1<<(1<<i)))

@lru_cache(None)
def bad(g):
    es=edges(g)
    e=len(es)
    res=word(e)
    for p in range(1<<len(g)):
        conflict=0
        for i,(x,y) in enumerate(es):
            a,b=p>>x&1,p>>y&1
            if a==b:conflict |= (word(e)^blue(e,i)) if a else blue(e,i)
        res&=conflict
        if not res:break
    return res

@lru_cache(None)
def positions(g,x,T):
    return tuple(i for i,(y,z) in enumerate(edges(g))
                 if (y==x and T>>z&1) or (z==x and T>>y&1))

def anybit(e,a,i):
    s=1<<i
    y=blue(e,i) & (a | (a>>s))
    return y | y<<s

def allbit(e,a,i):
    s=1<<i
    y=blue(e,i) & (a & (a>>s))
    return y | y<<s

def proj(e,a,L):
    for i in L:a=anybit(e,a,i)
    return a

def rule(n,k):
    if k and n<=4:return 1
    if n==6 and k==2:return 2
    if k>=2 and n<=6 and n-k<=3:return 1
    return 0

def update(e,a,L,r):
    if r==0:return proj(e,a,L)
    if r==1:
        ans=0
        for i in L:
            b=proj(e,a,tuple(j for j in L if j!=i))
            ans|=allbit(e,b,i)
        return ans
    if r==2:
        i,j=L
        same=word(e)^(blue(e,i)^blue(e,j))
        return proj(e,a&same,L) | (proj(e,a&blue(e,i),L) & proj(e,a&blue(e,j),L))
    raise ValueError

def solve(g,w,upto=9,verbose=False,rule=rule,feedback=False):
    e=len(edges(g));B=bad(g)
    if not B:return (0,())
    A={0:B}
    prev={}
    def trace(S):
        out={}
        def rec(R):
            if R not in out and R:
                for x in prev[R]:
                    rec(R^(1<<x))
                out[R]=prev[R]
        rec(S)
        return tuple(sorted(out.items()))
    for size in range(1,min(upto,len(g))+1):
        for selected in combinations(range(len(g)),size):
            S=sum(1<<x for x in selected)
            cand=[]
            for x in selected:
                n=7+w[x]-(g[x]&S).bit_count()
                if n>7:continue
                a=A.get(S^(1<<x))
                if a is None:continue
                L=positions(g,x,g[x]&~S)
                r=rule(n,len(L))
                q=update(e,a,L,r)
                cand.append((q,x))
            if not cand:continue
            ans=word(e)
            for q,x in cand:
                ans&=q
            picks=[]
            for i,(q,x) in enumerate(cand):
                if q==word(e):continue
                without=word(e)
                for j,(t,y) in enumerate(cand):
                    if j>i or y in picks:without&=t
                if without!=ans:picks.append(x)
            if ans!=word(e):
                prev[S]=tuple(picks)
                A[S]=ans
                if not ans:
                    return size,trace(S)
                if feedback:
                    B &= ans
                    if not B:return size,('feedback',)
    return None,None

def report(gs,k,**opts):
    for a,g in gs:
        c=Counter()
        example=None
        for w in weights(len(g),k):
            if any(z.bit_count()>h+4 for z,h in zip(g,w)):continue
            f,t=solve(g,w,**opts)
            c[f]+=1
            if not f and example is None:example=w
        print(a,c,example,flush=True)

if __name__=='__main__':
    from stars import classes
    gs=[(a,g) for a,g in enumerate(classes(9)) if sum(map(int.bit_count,g))==28]
    report(gs,3,upto=6)

