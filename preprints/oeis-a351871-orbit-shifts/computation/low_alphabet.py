"""Finite modular certificate for tails with mixed parity and gcd <=3.
This does not establish that the remaining infinite tails exist.
No third-party imports. Run python -B low_alphabet.py.
"""
from itertools import product
from math import gcd


def triples():
    """All triples at an even-odd boundary modulo 3.
    Necessary conditions only, so division by 3 branches."""
    rows = {}
    for i,j in product(range(3),repeat=2):
        states=[(i,j,())]
        for options in ((1,3),(1,3),(2,)):
            states=[(v,z,w+(g,)) for u,v,w in states
                    for g in options for z in range(3)
                    if gcd(u,v,3)==gcd(g,3) and (u+v+g*g-g*z)%3==0]
        rows[i,j]=states
    return rows


def transitions(words,p):
    """At p>3 the maps are bijective before deleting forbidden inputs."""
    out={}
    for u,v in product(range(p),repeat=2):
        edges={}
        for j,w in enumerate(words):
            x,y=u,v
            for g in w:
                if x==0 and y==0:break
                x,y=y,(g+(x+y)*pow(g,-1,p))%p
            else:
                edges[j]=x*p+y
        out[u*p+v]=edges
    return out


def tensor(a,b):
    return {(x,y):{g:(u,b[y][g]) for g,u in a[x].items() if g in b[y]}
            for x in a for y in b}


def components(G):
    """Iterative Kosaraju with postorder, including self-loops."""
    rev={v:[] for v in G}
    for v,E in G.items():
        for u in E.values():rev[u].append(v)
    visited=set()
    order=[]
    for v in G:
        if v in visited:continue
        todo=[(v,False)]
        while todo:
            u,done=todo.pop()
            if done:
                order.append(u)
            elif u not in visited:
                visited.add(u)
                todo.append((u,True))
                todo.extend((z,False) for z in G[u].values())
    visited=set()
    ans=[]
    for v in reversed(order):
        if v in visited:continue
        S=set()
        todo=[v]
        while todo:
            u=todo.pop()
            if u not in visited:
                visited.add(u)
                S.add(u)
                todo.extend(rev[u])
        if len(S)>1 or v in G[v].values():
            ans.append(S)
    return sorted(ans,key=len,reverse=True)


def trim(G,p):
    groups=components(G)
    sizes=[(len(S),sum(u in S for v in S for u in G[v].values())) for S in groups]
    print('add prime',p,'vertices',len(G),'recurrent sizes (vertices,edges)',sizes)
    live=set().union(*groups)
    return {v:{g:u for g,u in G[v].items() if u in live}for v in live}


def main():
    for k,v in triples().items(): print(k,'->',v)
    A=(1,1,2)
    X=(3,1,2)
    w=(X,X+A*5)
    G=trim(transitions(w,5),5)
    for p in (11,13):
        G=trim(tensor(G,transitions(w,p)),p)
    for S in components(G):
        for v in S:
            assert sum(u in S for u in G[v].values())==1
        v=start=next(iter(S))
        sequence=[]
        for _ in range(len(S)):
            ((g,v),)=[(g,u) for g,u in G[v].items() if u in S]
            sequence.append(g)
        assert v==start
        if all(sequence):
            print('length',len(S),'only second word')
            continue
        W=tuple(t for j in sequence for t in w[j])
        for q in (17,19):
            if not components(transitions((W,),q)):
                print('length',len(S),'excluded by',q)
                break
        else:
            raise AssertionError('unexpected candidate')
    print('CHECKED')


if __name__=='__main__':
    main()
