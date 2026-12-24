"""Exact finite checks for the three research notes. Standard library only."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
import json

def clog(x):
    assert x >= 1
    return (x - 1).bit_length()

def filt(m):
    """The formal differences are evaluated on the whole cyclic group."""
    a = [int(x==0) for x in range(m)]
    b = m
    p = 2
    while p <= b:
        if b%p==0:
            a = [a[x]-a[(x+m//p)%m] for x in range(m)]
            while b%p==0:
                b //= p
        p += 1
    return a

def orthogonal():
    subs = 0
    for m in range(1,181):
        f = filt(m)
        assert f[0]==1 and set(f)<={-1,0,1}
        for n in range(1,m+1):
            if m%n==0:
                subs += 1
                if n==m:
                    assert f[0]==1
                else:
                    for s in range(n):
                        assert sum(f[t] for t in range(s,m,n))==0
    return {'cyclic_orders':180,'subgroups_including_trivial':subs}

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def exact_transform():
    inputs = list(product(range(3),repeat=4))
    base = (1,-1,-1,1)
    f = filt(3)
    C = {x for x in inputs if dot(x,base)%3==0}
    assert len(C)==27
    eligible = {tuple((v*t)%3 for v in base) for t in range(3)}
    for y in inputs:
        total=error=0
        for x in inputs:
            p = tuple(a*b%3 for a,b in zip(x,y))
            w = f[sum(p)%3]
            # Explicit sum of 27 products of four integer local functions.
            w2 = sum(f[(p[-1]+sum(s))%3]*prod(int(a==b) for a,b in zip(p,s))
                     for s in product(range(3),repeat=3))
            assert w==w2
            total += int(x in C)*w
            error += (int(x in C)+8*(x[0]+2*x[1]-x[3]*x[2]))*w
        assert total==27*int(y in eligible)
        assert (3*error-int(y in eligible))%8==0
    return {'inputs':len(inputs),'outputs':len(inputs),'code_size':len(C),
            'dual_size':len(eligible),'modulus':8,'local_products':27}

def side(x,S):
    return tuple(x[i] for i in sorted(S))

def cut(C,S):
    """Check all rows, including the absence of overlaps between unequal neighbourhoods."""
    T=set(range(len(next(iter(C)))))-set(S)
    neigh=defaultdict(set)
    for x in C:
        neigh[side(x,S)].add(side(x,T))
    index={}
    rev={}
    states={}
    for a,bs in neigh.items():
        cell=frozenset(bs)
        k=index.setdefault(cell,len(index))
        for b in bs:
            assert rev.setdefault(b,k)==k
        states[a]=k
    return len(index), {x:states[side(x,S)] for x in C}

def heisenberg():
    G=list(product(range(3),repeat=3))
    H=[x for x in G if x[:2]==(0,0)]
    def mul(a,b):
        return ((a[0]+b[0])%3,(a[1]+b[1])%3,(a[2]+b[2]+a[0]*b[1])%3)
    assert {a for a in G if all(mul(a,b)==mul(b,a) for b in G)}==set(H)
    assert any(mul(a,b)!=mul(b,a) for a in G for b in G)
    C={(a,b,mul(a,z),mul(b,z)) for a,b,z in product(G,G,H)}
    assert len(C)==27*27*3
    for x in C:
        a,b,c,d=x
        assert a[:2]==c[:2] and b[:2]==d[:2]
        assert (a[2]-b[2]-c[2]+d[2])%3==0
    result={}
    for k in (1,2,3):
        for S in combinations(range(4),k):
            rank,_=cut(C,S)
            assert rank==(27 if k!=2 else 3 if S[1]-S[0]==2 else 243)
            capacities=[]
            for edges in (((0,1),(2,3)),((0,3),(1,2))):
                c=27**sum((u in S)!=(v in S) for u,v in edges)
                capacities.append(min(c,27**min(k,4-k)))
            assert rank<=sum(capacities)
            result[''.join(str(i+1) for i in S)]=[rank,capacities]
    return {'size':len(C),'cut_rank_and_capacities':result}

def component(n,edges,k):
    A={edges[k][0]}
    while True:
        new=set(A)
        for i,(u,v) in enumerate(edges):
            if i!=k and (u in A or v in A):
                new.update((u,v))
        if new==A:
            assert edges[k][1] not in A
            return A
        A=new

def tree(C,edges,dims,groups,P=5):
    V=range(len(next(iter(C))))
    assert len(edges)+1==len(V)
    alph=[sorted({x[v] for x in C}) for v in V]
    incident=[[i for i,e in enumerate(edges) if u in e] for u in V]
    m=[]; states=[]
    for k in range(len(edges)):
        x,z=cut(C,component(len(V),edges,k))
        m.append(x); states.append(z)
    rad=[(x+d*s-1)//(d*s) for x,d,s in zip(m,dims,groups)]
    W=[prod(rad[:i]) for i in range(len(edges))]
    L=P+clog(prod(m)**2)
    R=prod(rad)
    B=L*(R-1)+clog(R)
    local=[]
    for u in V:
        rule={(x[u],tuple(states[e][x] for e in incident[u])) for x in C}
        table=defaultdict(Fraction)
        for a,labels in rule:
            visible=[]
            power=0
            for e,k in zip(incident[u],labels):
                j,h=divmod(k,rad[e])
                s,d=divmod(j,dims[e])
                assert s<groups[e]
                visible.append((s,d))
                power+=W[e]*h*(1 if u==edges[e][0] else -1)
            table[a,tuple(visible)]+=Fraction(2)**(L*power-int(u==0))
        assert max(map(abs,table.values()))<=2**B
        local.append(table)
    edge_slots=[list(product(range(s),range(d))) for s,d in zip(groups,dims)]
    largest=Fraction()
    for x in product(*alph):
        total=Fraction()
        for ij in product(*edge_slots):
            total+=prod(local[u].get((x[u],tuple(ij[e] for e in incident[u])),0) for u in V)
        diff=total-Fraction(int(x in C),2)
        error=abs(diff-round(diff))
        assert error<=Fraction(1,2**(P+1))
        largest=max(largest,error)
        if R==1:
            assert diff==0
    return {'codewords':len(C),'tested_inputs':prod(map(len,alph)),'states':m,
            'capacities':dims,'groups':groups,'Nterms':prod(groups),
            'R':R,'height_bound':B,'P':P,'largest_error':str(largest)}

def run():
    path=((0,1),(2,1))
    star=((0,1),(2,0),(0,3))
    tests={}
    tests['independent_binary']=tree({(a,(a,b),b) for a,b in product(range(2),repeat=2)},
                                    path,[1,1],[1,1])
    tests['independent_binary_exact']=tree({(a,(a,b),b) for a,b in product(range(2),repeat=2)},
                                         path,[1,1],[2,2])
    tests['cyclic_check_4']=tree({(a,b,(a+b)%4) for a,b in product(range(4),repeat=2)},
                                path,[2,1],[1,2])
    tests['repetition_ternary']=tree({(a,a,a,a) for a in range(3)},star,[1,2,1],[1,1,1])
    tests['three_independent_bits']=tree({((a,b,c),a,b,c) for a,b,c in product(range(2),repeat=3)},
                                         star,[1,1,1],[1,1,2])
    # G is S3. In this code b is a right translate of a by A3.
    # The last two coordinates preserve the full common symbol.
    G=list(permutations(range(3)))
    def even(x):
        return sum(x[i]>x[j] for i,j in combinations(range(3),2))%2==0
    C={(a,b,b) for a,b in product(G,G) if even(a)==even(b)}
    for s,d in [([1,1],[1,2]),([1,2],[2,3])]:
        tests['S3_'+str(prod(s))]=tree(C,path,d,s)
    return dict(orthogonality=orthogonal(),local=exact_transform(),
                group=heisenberg(),trees=tests)

if __name__=='__main__':
    print(json.dumps(run(),indent=2,ensure_ascii=False))
