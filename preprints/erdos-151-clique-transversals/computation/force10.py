from budget10 import *
@cache
def markedQ(g,k=4):
    p=[k]*len(g)
    F=universe(g)
    for Y in range(1,F):
        if Y.bit_count()<2:continue
        v=3*Y.bit_count()-sum((g[j]&Y).bit_count()for j in bits(Y))
        if v>=k:continue
        leaves=sum(1<<j for j in bits(Y) if (g[j]&Y).bit_count()<2)
        for i in bits(F^Y):
            if leaves&~g[i] or not g[i]&Y:continue
            A=g[i]&Y
            if A.bit_count()==1 and not odd(g,A.bit_length()-1,F^Y):continue
            p[i]=min(p[i],v)
    return tuple(p)
@cache
def optimum(g):
    return tuple(F for F,*_ in sorted(cuts(g),key=lambda a:len(a[0])))
def elimination(L,S,trace=0):
    while S:
        B=localbudget([L[a]for a in S])
        T=[]
        for a in S:
            g=L[a]
            for F in optimum(g):
                if not admissible(g,F,B):break
            else:T.append(a)
        if trace:print('remaining',len(T),flush=True)
        if T==S:break
        S=T
    return S
def covers(g):
    # input dictionary W end masks hitting at least one violating subset
    cuts1=[]
    for F in optimum(g):
        K=[]
        for t in range(2,len(F)+1):
            for u in combinations(F,t):
                m=cover(u)
                K.append((tuple(bits(m)),6*(t-1)))
        cuts1.append(tuple(K))
    return cuts1
def show(g,Q0,allowed):
    C=covers(g)
    limit=sum(Q0)
    minima=tuple(min(allowed[d]) for d in degree(g))
    large=tuple(max(allowed[d]) for d in degree(g))
    used0=sum(large)
    seen=set()
    out=[]
    def go(V,amt):
        if V in seen:return
        seen.add(V)
        for cn in C:
            if any(sum(V[i]for i in W)<=p for W,p in cn):continue
            opts=set()
            for W,p in cn:
                if sum(minima[i] for i in W)>p:continue
                for i in W:
                    if V[i]>minima[i]:opts.add(i)
            for i in sorted(opts):
                q=max(v for v in allowed[degree(g)[i]] if v<V[i])
                if amt+q-V[i]<limit:continue
                go(V[:i]+(q,)+V[i+1:],amt+q-V[i])
            return
        out.append(V)
    go(large,used0)
    return out
def main(cap=4):
    L=all_links()
    S=elimination(L,[a for a,g in enumerate(L) if sum(degree(g))==3*len(g)],1)
    fixed=defaultdict(set)
    for a in S:
        for d,q in zip(degree(L[a]),markedQ(L[a],cap)):fixed[d].add(q)
    print('fixed',fixed,flush=True)
    n=0
    for a in S:
        g=L[a];q=markedQ(g,cap)
        V=show(g,q,fixed)
        if V:
            n+=1
            if n<=14:print(a,degree(g),q,max(V,key=sum),sum(q)-max(map(sum,V)),len(V),flush=True)
    print(n,flush=True)
if __name__=='__main__':main(int(sys.argv[1])if len(sys.argv)>1 else 4)
