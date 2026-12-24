"""Generate Lean cuts for a shifted dyadic certificate (no trust in this search)."""
from pathlib import Path
import math
from functools import lru_cache
from sys import argv
from a262922_phase_plan import stats
C=2**30
BASE=Path(__file__).resolve().parent
def produce(R,h,w,t,maxcost=8000,save=True):
    W=1<<w
    stem=f'A262922Phase{R}'
    assert 1+t<4*W and 1<=h<=R-8 and h%2 and R%2==0 and R>=18
    header=['import A262922PhaseLink','open A262922PhaseTree A262922PhaseLink',
            'set_option maxRecDepth 32768','set_option maxHeartbeats 0','set_option Elab.async false','',f'namespace {stem}','']
    proofs=[]
    @lru_cache(None)
    def kids(i,y,p):
        if W>0 and y%W and i*math.gcd(W,y)<2*W:return ()
        if i>t or 2*y>C or ((1<<(R-7))*y<6*W*i and (C+i-h)*y%(2*W)==(W*i*p)%(2*W)):
            raise ValueError((i,y,p))
        m=math.gcd(i//math.gcd(C,i),y)
        A=math.gcd(C,C+i-h)
        if p or A==1:
            if m==1:return ((i+1,y+W*(i+R),(p+C+i-h+R)%2),)
            return ((i+1,y//m,p),)
        return tuple((i+1,y//(m*(1<<k)),u) for k in range(1,math.gcd(A,y).bit_length())
                     for u in ((0,1) if 1<<k==A else (1,)))
    @lru_cache(None)
    def cost(i,y,p):
        return 1+sum(cost(*z) for z in kids(i,y,p))
    @lru_cache(None)
    def emit(i,y,p):
        local=cost(i,y,p)
        if local<=maxcost:
            body='by decide +kernel'
        else:
            layer={(i,y,p)}
            n=0
            while layer:
                layer={z for q in layer for z in kids(*q)}
                n+=1
                if len(layer)>=4 or n>=12 or max((cost(*z) for z in layer),default=0)<maxcost:break
            cut=sorted(layer)
            names=[emit(*z) for z in cut]
            pairs=','.join(f'({z},{u})' for j,z,u in cut)
            body='by\n  apply link (t:='+str(t+1-i-n)+') '+str(n)+' ['+pairs+'] (by decide +kernel)\n'
            body+='  simp only [List.all_cons,List.all_nil,Nat.reduceAdd,'+','.join(names)+',Bool.and_true]'
        name=f'c{len(proofs)}'
        proofs.append(f'private theorem {name} : closed {R} {h} {W} {t+1-i} {i} {y} {p}=true := {body}\n')
        return name
    ids=range((6*R+15).bit_length())
    sub=[]
    for k in ids:
        names=[emit(1,W*x,p) for x in (1<<k,R+(1<<k)) for p in (0,1)]
        sub.append(f'private theorem part{k} : seed {R} {h} {W} {t} {k}=true := by\n  simp only [seed,Nat.reduceMul,Nat.reduceAdd,Nat.reducePow,'+','.join(names)+',Bool.and_true]\n')
    theorem=f'theorem phase{R} : solve {R} {h} {W} {t}=true := by\n  change (['+','.join(map(str,ids))+f'].all (seed {R} {h} {W} {t}))=true\n'
    theorem+='  simp only [List.all_cons,List.all_nil,'+','.join(f'part{k}' for k in ids)+',Bool.and_true]\n'
    data='\n'.join(header+proofs+sub+[theorem, 'end '+stem, f'#print axioms {stem}.phase{R}\n'])
    if not save:return data
    path=BASE/(stem+'.lean')
    path.write_text(data,encoding='utf-8')
    print(path.name,len(proofs),'nodes',len(data),'bytes',flush=True)
if __name__=='__main__':
    produce(*map(int,argv[1:]))
