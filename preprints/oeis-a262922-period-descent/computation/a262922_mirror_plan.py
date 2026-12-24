"""Seek certificates for integral prefixes at odd R. All are rechecked by Lean."""
from math import gcd
from pathlib import Path
from sys import argv
from collections import defaultdict

C=1<<30
BASE=Path(__file__).resolve().parent
def children(R,h,i,y,p):
    m=gcd(i//gcd(i,C),y)
    A=gcd(i-h,C)
    if p or A==1:
        if m==1:yield y+R+i,(p+i-h+R)%2
        else:yield y//m,p
    else:
        for k in range(1,gcd(A,y).bit_length()):
            z=y//(m<<k)
            yield z,1
            if 1<<k==A:yield z,0

def search(R,h,limit=174,max_cost=10**7):
    states={(f+(1<<k),p):1 for k in range((6*R+15).bit_length()) for f in (0,R) for p in (0,1)}
    cost=nodes=peak=0
    for i in range(1,limit+1):
        new=defaultdict(int)
        nodes+=len(states);cost+=sum(states.values());peak=max(peak,len(states))
        if cost>=max_cost:break
        for (y,p),w in states.items():
            if y>C//2:return None
            for child in children(R,h,i,y,p):new[child]+=w
        if not new:return cost,nodes,i,h,peak
        states=new
    return None

def best(R,limit=174,range_h=None):
    winner=None
    for h in (range_h or range(1,R-7,2)):
        trial=search(R,h,limit,winner[0] if winner else 10**7)
        if trial and (not winner or trial<winner):winner=trial
    return winner

def produce(low=15,high=149):
    source=['import A262922MirrorExclusion','',f'namespace A262922Odd{high}',
      'open A262922MirrorExclusion A262922MirrorTree A262922PeriodLift',
      'open A262922PhaseOriginal OMA.S_oeis_a262922','',
      'set_option maxHeartbeats 0','set_option maxRecDepth 32768','set_option Elab.async false','']
    report=['R,h,depth,states,nodes,peak']
    nums=list(range(low,high+1,2))
    for R in nums:
        result=best(R)
        if result is None: raise ValueError(R)
        cost,nodes,t,h,peak=result
        report.append(f'{R},{h},{t},{nodes},{cost},{peak}')
        source.extend([f'private theorem solve{R} : solve {R} {h} {t}=true := by decide +kernel',
        f'theorem r{R} (u T N : ℕ) : ¬ Witness {R} u T N :=',
        f'  excludes (h:={h}) (t:={t}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) solve'+str(R),''])
    def statement(name,L,H):
        source.extend([f'theorem {name} (R : ℕ) (lo : {L} ≤ R) (hi : R ≤ {H}) (od : R%2=1) :',
                       '    ∀ u T N, ¬ Witness R u T N := by'])
    groups=[]
    for a in range(0,len(nums),8):
        block=nums[a:a+8]
        name=f'g{block[-1]}'
        groups.append((name,block[-1]))
        statement(name,block[0],block[-1])
        source.append('  rcases (show '+' ∨ '.join('R='+str(r) for r in block)+' by omega) with '+'|'.join(['rfl']*len(block)))
        source.extend(f'  · exact r{R}' for R in block)
        source.append('')
    statement('h2',low,high)
    for name,end in groups[:-1]:
        source.extend([f'  by_cases h{end} : R ≤ {end}',f'  · exact {name} R (by omega) h{end} od'])
    source.extend([f'  exact {groups[-1][0]} R (by omega) hi od','',
        f'theorem original (R : ℕ) (lo : {low} ≤ R) (hi : R ≤ {high}) (od : R%2=1) :',
        '    ∀ u : ℕ, 0 < u → ¬ IsQuasiPeriodic (sequence R u) :=',
        '  no_qp (by omega) (h2 R lo hi od)','',f'end A262922Odd{high}','',
        f'#print axioms A262922Odd{high}.h2',f'#print axioms A262922Odd{high}.original',''])
    (BASE/f'A262922Odd{high}.lean').write_text('\n'.join(source),encoding='utf-8')
    (BASE/f'A262922_Mirror_{high}.csv').write_text('\n'.join(report)+'\n',encoding='utf-8')
    print('R,h,depth,states,nodes,peak',len(nums),sorted(report[1:],key=lambda line:int(line.split(',')[4]))[-5:],flush=True)
if __name__=='__main__':produce(*map(int,argv[1:]))
