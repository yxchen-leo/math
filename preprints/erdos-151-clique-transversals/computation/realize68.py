"""Add simultaneous constraints on the parts of the other links beyond A."""
from outside68 import *
def consistent(F,rows,keys,prof,g,w):
    n=len(g)
    def near(p,q):
        if p==q:return -1
        a,b=sorted([p,q])
        return F.named(('near',a,b))
    active={}
    for x in range(n):
        # Make a table of allowed labeled tail graphs, assigning all Y-vertices
        # with the same role in an arbitrary order using slot variables.
        tail=7+w[x]-g[x].bit_count()
        E={(a,b):F.var() for a,b in combinations(range(tail),2)}
        roles=defaultdict(list)
        tails=defaultdict(list)
        for label,k in keys[x].items():
            for p,r in enumerate(label):roles[p,r].append(k)
            for H,t in prof[x][label]:tails[H].append(k)
        for H in tails:
            q=F.var();F.clause(-q,*tails[H])
            for (a,b),v in E.items():F.clause(-q,v if H[a]>>b&1 else -v)
            tails[H]=q
        F.clause(*tails.values())
        Y={a:D for a,(D,_) in rows.items() if D>>x&1}
        valid_slots={a:[] for a in Y}
        for p in range(tail):
            items=[]
            for a,D in Y.items():
                label=roles[p,g[x]&D]
                if not label:continue
                m=F.var();F.clause(-m,a)
                F.clause(-m,*label)
                items.append(m)
                valid_slots[a].append((p,m))
            # Every chosen slot must contain exactly one actual vertex.
            F.eq(items,1)
        for a,sl in valid_slots.items():F.eq([v for i,v in sl],1,a)
        # Two actual vertices with common A-neighbors have the same
        # adjacency at every common neighbor. If the two A-neighbors
        # are adjacent there can be no such edge.
        for a,b in combinations(Y,2):
            common=Y[a]&Y[b]
            force = all((D.bit_count() == 2 and D&g[x]) or (D.bit_count()==3 and (D&g[x]).bit_count()==2) for D in (Y[a],Y[b]) if True) and not rows[a][1] and not rows[b][1]
            X=sum(1<<z for z in rows[a][1]);Z=sum(1<<z for z in rows[b][1])
            forbid=bool(X&(Y[b]|Z) or Z&Y[a])
            if common.bit_count()<=1 and not force and not forbid:continue
            same=near(a,b)
            if forbid:F.clause(-same)
            if force and forbid:F.clause(-a,-b)
            if any(g[z]&common for z in bits(common)):F.clause(-same)
            for u,p in valid_slots[a]:
                for v,q in valid_slots[b]:
                    if u==v:continue
                    if force:
                        for s in range(tail):
                            if s not in (u,v):
                                F.clause(-p,-q,-E[tuple(sorted((s,u)))],-E[tuple(sorted((s,v)))])
                    e=E[tuple(sorted((u,v)))]
                    F.clause(-p,-q,-e,same)
                    F.clause(-p,-q,e,-same)
        active[x]=valid_slots
    return active
if __name__=='__main__':run(9,consistent,True)
