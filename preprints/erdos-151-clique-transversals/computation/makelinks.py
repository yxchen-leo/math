"""Create the full link classification certificate, without consuming
an isomorphism oracle. Each code is a cut or a checked permutation.
"""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from rimkernel import edges,bits
from stars import classes
from collections import Counter

examples=[g for g in classes(9) if sum(map(int.bit_count,g))==28]

def match(g,h):
    if sorted(map(int.bit_count,g))!=sorted(map(int.bit_count,h)):return
    def go(perm):
        i=len(perm)
        if i==9:return tuple(perm)
        for x in range(9):
            if x in perm or g[i].bit_count()!=h[x].bit_count():continue
            if not all((g[i]>>j^h[x]>>y)&1==0 for j,y in enumerate(perm)):continue
            w=go(perm+[x])
            if w:return w
    return go([])

def solve(h):
    es=edges(h)
    assert len(es)==14
    for p in range(256):
        c=0
        for i,j in es:
            if (p>>i^p>>j)&1==0:c+=1
            if c>1:break
        if c<=1:return p
    for b,g in enumerate(examples):
        perm=match(g,h)
        if perm is not None:
            z=(b<<36)+sum(x<<(4*i) for i,x in enumerate(perm))
            assert z>=512
            return z
    raise AssertionError(h)

def profiles(a,y):
    def inner(i,j):
        if j<i:i,j=j,i
        return i!=j and y>>(j*(j-1)//2+i)&1
    if y.bit_count()<2:return
    if any(inner(i,j) and inner(i,k) and inner(j,k) for i,j,k in combinations(range(a),3)):return
    options=[p for p in range(1,1<<a) if not any(inner(i,j) for i,j in combinations(bits(p),2))]
    for P in combinations_with_replacement(options,8-a):
        if sum(map(int.bit_count,P))+y.bit_count()!=6+a:continue
        def edge(i,j):
            if j<i:i,j=j,i
            if i==j:return 0
            if j<a:return inner(i,j)
            if j<8:return P[j-a]>>i&1
            return i>=a
        h=tuple(sum(edge(i,j)<<j for j in range(9)) for i in range(9))
        yield P,h

def build():
    s='import Candidates\n\n/-! All admissible three- and four-vertex non-neighborhoods. -/\nnamespace Rim151\n\n'
    stat=Counter()
    for a,limit in [(3,8),(4,64)]:
        for y in range(limit):
            codes=[]
            for P,g in profiles(a,y):
                z=solve(g)
                codes.append(z)
                stat['cut' if z<512 else 'isomorphism']+=1
            body=','.join(str(z) for z in codes)
            s+=f'''set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem pass{a}_{y} : checked {a} {y} [{body}] = true := by decide +kernel

'''
        s+=f'theorem line{a} (y : Nat) (hy : y < {limit}) : ∃ L, checked {a} y L = true := by\n'
        s+='  interval_cases y\n'
        s+=''.join(f'  · exact ⟨_,pass{a}_{y}⟩\n' for y in range(limit))+'\n'
    s+='end Rim151\n\n#print axioms Rim151.line3\n#print axioms Rim151.line4\n'
    Path("LinkTables.lean").write_text(s,encoding="utf8")
    print(stat)
if __name__=="__main__":build()

