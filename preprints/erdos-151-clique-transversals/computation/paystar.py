"""Remove an independent set of initial vertices in a central link g.
Each initial vertex x pays one rim edge xy. The remaining vertices may
be peeled using all edges to later vertices and all paid edges.
"""
from sponsor import *
from links import independent
from itertools import product
def cast(mask,D):
    return sum(1<<u for i,u in enumerate(bits(D)) if mask>>i&1)
def castfamily(f,D):
    return frozenset(cast(u,D) for u in bits(f))
@cache
def masks(D):
    return tuple(cast(i,D)for i in range(1<<D.bit_count()))
def prune(choices):
    A=[]
    for B,J in sorted(set(choices),key=lambda a:(len(a[1])-len(a[0]),-len(a[0]))):
        if not any(B<=C and J>=K for C,K in A):
            A.append((B,J))
    return tuple(A)

def profiles(h,i,p):
    D=h[i]
    xs=tuple(bits(D))
    def projectmask(m):
        return sum(1<<a for a,u in enumerate(p) if m>>u&1)
    B=frozenset(projectmask(M)for M in masks(D) if cut(h,M))
    return [(B,frozenset(projectmask(cast(z,D))for z in bits(q)))for q in possible(h,i)]
@cache
def traits(n,d):
    R=set()
    for m in (8,9):
        for h in readlinks(m):
            if n==m==8 and d==4:continue
            if n==m==9 and d==5:continue
            for i,r in enumerate(h):
                if r.bit_count()!=d:continue
                for p in permutations(bits(r)):R.update(profiles(h,i,p))
    return prune(R)
def view(L):
    return tuple((maximal(B),maximal(J))for B,J in L)
def typed(n,D):
    L=traits(n,D.bit_count())
    return tuple((frozenset(cast(m,D) for m in B),frozenset(cast(y,D)for y in J)) for B,J in L)
@cache
def roots(g):
    V=universe(g)
    R=[]
    for I in range(1,V):
        if not independent(g,I):continue
        R.append(I)
    return sorted(R,key=lambda m:(-m.bit_count(),m))
@cache
def profiles_weak(D):
    c=D.bit_count()
    F=frozenset({0}|set(1<<i for i in bits(D)))
    if c==2:return ((frozenset({0}),frozenset({0})),)
    if c>=4:return ((F,F),)
    return tuple((F-{1<<i},F) for i in bits(D))

def test(g,profile):
    V=universe(g)
    R=roots(g)
    for I in R:
        src=tuple(bits(I));rest=V^I
        flags=[maximal(profile[x][1]) for x in src]
        if flags and max(L[0] for L in flags)==0:continue
        for choice in product(*flags):
            pay=[0]*len(g)
            for x,M in zip(src,choice):
                for a in bits(M):pay[a]|=1<<x
            D=0;order=[]
            while True:
                old=D
                for y in bits(rest&~D):
                    m=pay[y]|(D&g[y])
                    if m not in profile[y][0]:
                        D|=1<<y;order.append(y)
                if old==D:break
            if D==rest:return I,choice,tuple(order)
    return None

def search(a,mode=0):
    g=all_links()[a]
    C=[profiles_weak(x) if mode==0 else typed(len(g),x) for x in g]
    count=0
    st=monotonic()
    for prof in product(*C):
        count+=1
        if not test(g,prof):
            print(a,degree(g),count,'open',view(prof),round(monotonic()-st,2),flush=True)
            return prof
    print(a,degree(g),count,'out',round(monotonic()-st,2),flush=True)
def report():
    for i in range(2,6):print('trait',i,view(traits(10,i)),flush=True)
    for a in [0,1,2,3,4,5,6,61,63,64,65,66,67,840,870,900,916,931]:
        search(a)
if __name__=='__main__':report()
