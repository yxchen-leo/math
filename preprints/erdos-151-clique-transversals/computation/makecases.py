"""Emit local restoration certificates. Each list of Events is a proof
of an empty rim-color word, conditional on three units of degree excess
being distributed within the specified tolerances."""
from traces import *
from pathlib import Path

def pack_edges(g):
    return sum((x+16*y)<<(8*i) for i,(x,y) in enumerate(edges(g)))

def certifytrace(g,m,t):
    states={0:bad(g)}
    for S,x,r in t:
        s=S^(1<<x)
        k=(g[x]&~S).bit_count()
        n=7+m[x]-(g[x]&S).bit_count()
        assert [n<=7,1<=k<=3 and n<=k+3,k==2 and n<=6][r]
        a=states.get(s,word(14))
        states[S]=states.get(S,word(14)) & update(14,a,positions(g,x,g[x]&~S),r)
    assert not states[S]

def writecase(a,g):
    picks=prune(g)
    s=''
    s+=f'def g{a} : Nat := {pack_edges(g)}\n\n'
    s+=f'def bad{a} : Nat := 0x{bad(g):x}\n\n'
    ts=[]
    for m,t in picks:
        certifytrace(g,m,t)
        cap=sum(x<<(2*i) for i,x in enumerate(m))
        steps=','.join('⟨%d,%d,%d⟩'%(S^(1<<x),x,r) for S,x,r in t)
        ts.append(f'⟨{cap},[{steps}]⟩')
    s+=f'def trace{a} : List Trace := [\n  '+',\n  '.join(ts)+']\n\n'
    s+=f'''set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem test{a} : verified g{a} bad{a} trace{a} = true := by decide +kernel

theorem cert{a} : Certified g{a} := ⟨_,_,test{a}⟩
'''
    return s

if __name__=='__main__':
    import sys
    b=[]; ids=[]
    for a,g in enumerate(classes(9)):
        if sum(map(int.bit_count,g))!=28: continue
        if len(sys.argv)>1 and str(a) not in sys.argv[1:]: continue
        b.append(writecase(a,g))
        ids.append(a)
    text = "import RimCoverage\n\n/-! Fourteen certified local restoration calculations. -/\nnamespace Rim151\n\n"
    text += "\n".join(b)
    text += "\n\ndef examples : List Nat := ["+",".join(f"g{i}" for i in ids)+"]\n\n"
    text += "theorem all_certified (g : Nat) (hg : g ∈ examples) : Certified g := by\n"
    text += "  simp only [examples,List.mem_cons,List.not_mem_nil,or_false] at hg\n"
    text += "  rcases hg with "+"|".join("rfl" for i in ids)+"\n"
    text += "".join(f"  · exact cert{i}\n" for i in ids)
    text += "\nend Rim151\n\n#print axioms Rim151.all_certified\n"
    Path("NineTables.lean").write_text(text,encoding="utf8")

