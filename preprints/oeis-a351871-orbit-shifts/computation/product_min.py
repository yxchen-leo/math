"""Exact potential for the minimum product of actual gcds.
Run python -B product_min.py for diagnostics, add --lean for the Lean table.
"""
from fractions import Fraction
from math import lcm,prod
from product_rate import cells

def calculate():
    E={}
    for g,v,u in cells():
        E.setdefault((v,u),g)
    V={v:Fraction(1) for v,u in E}
    path={v:[] for v in V}
    for i in range(110):
        old=V.copy()
        for (v,u),g in E.items():
            r=Fraction(192,g**18)*V[v]
            if V[u]<r:
                V[u]=r
                path[u]=path[v]+[(v,g,u)]
        if old==V: break
    assert V==old and len(V)==108
    D=lcm(*(x.denominator for x in V.values()))
    assert D==9*2**30
    assert min(V.values())==1 and max(V.values())==3**24
    for g,v,u in cells():
        assert 192*V[v] <= g**18*V[u]
    return V,path,E,D

def lean(V,D):
    print('def facTable : ℕ → ℕ → ℕ')
    for (x,y),q in sorted(V.items()):
        assert (q*D).denominator==1
        print(f'  | {x}, {y} => {int(q*D)}')
    print(f'  | _, _ => {D}')

def tight(V,E):
    out={v:[] for v in V}
    for (v,u),g in E.items():
        if 192*V[v]==g**18*V[u]:
            out[v].append((u,g))
    reach={v:{u for u,g in a} for v,a in out.items()}
    for w in V:
        for v in V:
            if w in reach[v]:reach[v].update(reach[w])
    return {v:[(u,g) for u,g in a if v in reach[u]] for v,a in out.items() if v in reach[v]}

if __name__=='__main__':
    import sys
    V,path,E,D=calculate()
    if '--lean' in sys.argv:
        lean(V,D)
    else:
        p=path[max(V,key=V.get)]
        print(len(V),len(E),D,'largest deficit',max(V.values()))
        print('extremal path',len(p),prod(g for v,g,u in p),p)
        a=tight(V,E)
        print(len(a),'recurrent vertices',sum(map(len,a.values())),'recurrent edges')
        while a and all(len(b)==1 for b in a.values()):
            z=next(iter(a))
            word=[]
            while z in a:
                z,g=a.pop(z)[0]
                word.append(g)
            print('cycle',len(word),prod(word),word)
        if a: print(a)
