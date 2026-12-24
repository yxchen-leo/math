"""Finite part of the degree-nine splitting lemma. Python 3.10 or later.
Only links.py and the standard library are used. No external solver, saved
graph list or floating-point inequality is involved. All masks are 0-based.
"""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,permutations,product
from links import graphs,bits

# Symmetric 12 by 12 matrix. Row i starts at the diagonal.
WEIGHTS=(
(0,0,-4,0,0,0,-1,0,0,0,-4,-1),
(7,0,0,0,5,-1,0,0,0,0,0),
(-7,-4,-4,-2,-5,-4,-4,-3,-4,-4),
(0,0,1,-1,-1,0,1,-4,0),
(0,1,-1,0,0,0,-4,-1),
(2,-3,1,1,5,0,1),
(-5,-4,-1,-1,-2,-2),
(-2,0,0,-1,1),
(0,0,-4,-1),
(0,-3,0),
(-4,-3),
(-2,))
def price(i,j):
    return WEIGHTS[min(i,j)][abs(i-j)]
def reverse(i):
    c,p=divmod(i,4)
    return c*4+(p%2)*2+p//2
def check_triangle():
    assert all(len(t)==12-i for i,t in enumerate(WEIGHTS))
    totals=Counter()
    for u,v,w in product(range(12),repeat=3):
        t=price(u,reverse(w))+price(v,reverse(u))+price(w,reverse(v))
        assert t<=0,(u,v,w,t)
        totals[t]+=1
    print('triangles',sum(totals.values()),max(totals),totals[0],flush=True)

def edges(g):
    return [(x,y)for x,r in enumerate(g)for y in bits(r) if x<y]
def universe(g):
    return (1<<len(g))-1
def restrict(g,L):
    return tuple(sum((g[x]>>y&1)<<j for j,y in enumerate(L))for x in L)
@cache
def ones(n,i):
    """Words with bit i set, among all n-bit words."""
    z=(1<<i)
    return (((1<<(1<<n))-1)//(1+(1<<z)))<<z
@cache
def blockers(g):
    E=edges(g)
    e=len(E)
    full=(1<<(1<<e))-1
    ok=full
    for coloring in range(1<<len(g)):
        clash=0
        for i,(x,y) in enumerate(E):
            b=coloring>>x&1
            if b==coloring>>y&1:
                clash|=ones(e,i) if b else full^ones(e,i)
        ok&=clash
        if not ok:break
    return ok
@cache
def hard(g,i):
    if len(g)<=8:return 0
    return int(bool(blockers(restrict(g,list(bits(universe(g)^(1<<i)))))))
@cache
def reach(g,i,skip):
    """The component of i after removing the mask skip."""
    assert not skip>>i&1
    M=1<<i
    while True:
        old=M
        for y in bits(old):M|=g[y]&~skip
        if M==old:return M
@cache
def special(g,i):
    if g[i].bit_count()!=3:return 0
    for a,b in combinations(bits(g[i]),2):
        if g[a]==g[b] and g[a].bit_count()==2:return 1
        if reach(g,i,(1<<a)|(1<<b)).bit_count()+2<len(g):return 1
    return 0

def universe_of_links():
    A=[]
    for n in (8,9):
        for g in graphs(n):
            if not all(2<=v.bit_count()<=4 for v in g):continue
            if not blockers(g):continue
            for i,r in enumerate(g):
                # Single-vertex cuts that can affect the release of a
                # neighbor t in the second layer.
                for t in bits(r):
                    if reach(g,i,1<<t).bit_count()+1<len(g):
                        assert r.bit_count()==2 and g[t].bit_count()==4
            A.append(g)
    counts=Counter(map(len,A))
    print('links',sorted(counts.items()),flush=True)
    assert counts=={8:7,9:53}
    return tuple(A)

@cache
def relations(g,x):
    """(set to protect, the first other endpoint, optional second, xor)"""
    E=edges(g)
    B=blockers(g)
    L=set()
    for i,(a,b) in enumerate(E):
        if x not in (a,b):continue
        for j,(c,d) in enumerate(E):
            if i==j:continue
            bad=B&(ones(len(E),i)^ones(len(E),j))
            if bad!=0 and bad!=B:continue
            R=(1<<a)|(1<<b)|(1<<c)|(1<<d)
            L.add((R,a+b-x,c+d-x if x in (c,d) else -1,int(bool(bad))))
    return tuple(sorted(L))
@cache
def parts(g,R):
    M=universe(g)^R
    out=[]
    while M:
        z=reach(g,M.bit_length()-1,R)
        out.append(z)
        M&=~z
    return out
@cache
def odd(g,i,S):
    """Does the remaining component of i contain an odd cycle?"""
    color={i:0}
    todo=[i]
    while todo:
        x=todo.pop()
        for y in bits(g[x]&~S):
            if y not in color:
                color[y]=1-color[x]
                todo.append(y)
            elif color[y]==color[x]:return True
    return False
@cache
def pair_forced(g,xor):
    """Some coloring of the rim must admit a nonempty set of extensions
    all having the given xor on the first two spokes.
    """
    n=len(g)
    full=(1<<(1<<n))-1
    OK={full}
    for i,j in edges(g):
        a,b=ones(n,i),ones(n,j)
        OK={s for S in OK for s in (S&~(a&b),S&(a|b)) if s}
    opposite=ones(n,0)^ones(n,1)
    wanted=opposite if xor else full^opposite
    return any(not S&~wanted for S in OK)
def possible_color(g,y,z,c,S):
    assert not S>>y&1
    if z<0:return odd(g,y,S)
    assert not S>>z&1
    order=[y,z]+list(bits(universe(g)&~S&~(1<<y)&~(1<<z)))
    return pair_forced(restrict(g,order),c)

def rules(g,H,x,M):
    # H and M encode incoming hard and special flags. M can be an
    # overestimate here. The rules use only the positions in N_g(x).
    adj=list(bits(g[x]))
    def compact(r):return sum(((r>>a)&1)<<k for k,a in enumerate(adj))
    checks=[]
    for R,y,z,b in relations(g,x):
        D=sum(q for q in parts(g,R) if q&~H)
        W=compact(R)
        details=[]
        for t in adj:
            if not (D>>t&1):
                details.append(-1)
                continue
            j=(g[t]&R).bit_count()
            c=g[t].bit_count()
            assert 1<=j<=c
            if j==1:details.append(1 if c==2 else 0)
            elif j==2 and c==3 and not M>>t&1:details.append(0)
            else:details.append(2)
        checks.append((W,adj.index(y),-1 if z<0 else adj.index(z),b,tuple(details)))
    return tuple(checks)

@cache
def pass_rule(h,i,p,rule):
    W,y,z,b,details=rule
    # i is v in the proposed link of x. p[k] is its k-th common
    # neighbor with v, in the order inherited from the link of v.
    S=1<<i
    fixed=sum(1<<p[k] for k in bits(W))
    for k,mode in enumerate(details):
        if mode<0:continue
        a=p[k]
        S|=1<<a
        for j in bits(h[a]&~h[i]&~(1<<i)):
            if mode==0 or (mode==1 and h[a].bit_count()!=4) or h[j].bit_count()==2:
                S|=1<<j
    while True:
        old=S
        for j,r in enumerate(h):
            if not (fixed|S)>>j&1 and (r&S).bit_count()>=2:S|=1<<j
        if S==old:break
    assert not S&fixed
    return possible_color(h,p[y],-1 if z<0 else p[z],b,S)

def enumerate_states(L):
    # Instead of all maps, only the two positions, together with
    # the degrees of the images of the common neighbors, are passed on.
    choices=defaultdict(list)
    for a,h in enumerate(L):
        for i,r in enumerate(h):
            for p in permutations(bits(r)):
                choices[r.bit_count(),hard(h,i)].append((a,i,p))
    @cache
    def options(n,c,b,checks,allow_special):
        out=set()
        for a,i,p in choices[c,b]:
            h=L[a]
            if n==len(h)==8 and c==4:continue
            if not allow_special and special(h,i):continue
            if all(pass_rule(h,i,p,r) for r in checks):
                out.add((a,i,tuple(h[z].bit_count() for z in p)))
        return frozenset(out)
    def local(g,H,x,M):
        return options(len(g),g[x].bit_count(),(H>>x)&1,rules(g,H,x,M),
                       bool(M>>x&1) or g[x].bit_count()!=3)
    def synchronize(g,U):
        # Compare the triangle count on each rim edge at its two ends.
        while True:
            V=[]
            for x,C in enumerate(U):
                if not C:return None
                for k,y in enumerate(bits(g[x])):
                    j=list(bits(g[y])).index(x)
                    seen={q[j] for a,i,q in U[y]}
                    if len(seen)<3:
                        C=frozenset((a,i,q) for a,i,q in C if q[k] in seen)
                if not C:return None
                V.append(C)
            if V==U:return V
            U=V
    D={}
    passed=0
    for a,g in enumerate(L):
        for H in range(1<<len(g)):
            V=[]
            for x in range(len(g)):
                p=local(g,H,x,universe(g))
                if not p:break
                V.append(p)
            else:
                passed+=1
                t=synchronize(g,V)
                if t:D[a,H]=t
    print('first filter',passed,len(D),flush=True)
    for _ in range(2):
        reverse_list=defaultdict(set)
        for (a,H),U in D.items():
            for x,C in enumerate(U):
                for b,i,q in C:
                    reverse_list[b,i,hard(L[a],x)].add((a,x))
        updated={}
        for (a,H),U in D.items():
            V=[frozenset((b,i,q) for b,i,q in C if (b,i) in reverse_list[a,x,(H>>x)&1])
               for x,C in enumerate(U)]
            t=synchronize(L[a],V)
            if t:updated[a,H]=t
        D=updated
        print('reverse filter',len(D),flush=True)
    return D,local

def proof():
    check_triangle()
    L=universe_of_links()
    D,local=enumerate_states(L)
    tests=Counter()
    for a,H in D:
        g=L[a]
        codes=[4*(r.bit_count()-2)+2*hard(g,x)+(H>>x&1) for x,r in enumerate(g)]
        score=sum(price(codes[x],codes[y]) for x,y in edges(g))-9*sum(special(g,x)for x in range(len(g)))
        if score>=1:
            tests[0]+=1
            continue
        # More than floor(-score/9) incoming special marks are required.
        # Only rules at x and its neighbors can depend on the mark at x.
        places=[x for x,r in enumerate(g) if r.bit_count()==3]
        tests[1]+=1
        for d in range(min(len(places),(-score)//9)+1):
            for at in combinations(places,d):
                M=sum(1<<i for i in at)
                tests[2]+=1
                assert any(not local(g,H,x,M) for x in range(len(g))), (g,H,M,score)
    print('local scores',tests[0],tests[1],tests[2],flush=True)
    print('integer certificate verified',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled.')
    proof()
