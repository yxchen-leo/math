"""Generate the short-interval certificates for the shifted odd parameters.
Lean rechecks both the coverage of the short list and every local test.
"""
from pathlib import Path
from math import gcd,isqrt,prod
from a262922_phase import v2

BASE=Path(__file__).resolve().parent

def least(i):
    if i%2:return 2
    i //= i&-i
    return 1000 if i==1 else next(p for p in range(3,i+1,2) if i%p==0)

def possible(R,h,E):
    return prod(least(i) for i in range(E-(R-6),E)) <= 6*E*gcd(E-h,1<<30)

def spaced(R,h,E,L,k):
    n=v2(E-h)-k
    p=E-R
    P=[]
    while len(P)<n:
        if p<L+8 or 23*p<14*(E-R)+36:raise ValueError((R,h,E,L,k))
        if all(p%q for q in range(2,isqrt(p)+1)):
            P.insert(0,p)
            p-=11
        else:p-=1
    return P

def produce(R,h,L,k):
    t=L-1
    short=[E for E in range(R-3,L) if possible(R,h,E)]
    rare=[E for E in range(L,R+350) if possible(R,h,E) and v2(E-h)>k]
    src=['import A262922ScaledRules','',f'namespace A262922ShortOdd{R}',
        'open A262922ScaledTree A262922ScaledRules A262922MirrorScaled A262922PeriodLift',
        'set_option maxRecDepth 32768','set_option maxHeartbeats 0','set_option Elab.async false','',
        f'private theorem data : check {R} {h} {t} {k} {short} {rare}=true := by decide +kernel','',
        f'private theorem run : solve {R} {h} {k} {t} false=true := by decide +kernel','']
    for e in short:
        if not e&(e-1):continue
        src.extend([f'private theorem q{e} : solve {R} {h} {v2(e-h)} {e-1} true=true := by decide +kernel',''])
    src.extend([f'theorem h2 (u T N : ℕ) : ¬ Witness {R} u T N := by',
        '  intro bad',
        f'  obtain ⟨M,n,E,s,w⟩ := A262922MirrorView.view bad (by decide) (by decide) (h:={h}) (by decide) (by decide) 65536',
        f'  have far (le : 1+{t} ≤ E) (safe : Cap s n {k} (1+{t})) : False :=',
        '    A262922ScaledRules.prefix_run w (by decide) (by decide) (by decide) le safe run',
        f'  by_cases big : {R}+350 ≤ E',
        '  · exact far (by omega) (long w big (by decide) (by decide))',
        f'  have part := classify w (by decide) (by omega) data',
        f'  by_cases early : E < 1+{t}',
        '  · rw [if_pos early] at part',
        '    simp only [List.mem_cons,List.not_mem_nil,or_false] at part'])
    if short:
        src.append('    rcases part with '+'|'.join('rfl' for _ in short))
        for e in short:
            if not e&(e-1):
                src.append(f'    · exact not_pow w {v2(e)} (by decide) (by decide)')
                continue
            src.extend([f'    · exact at_reset w (k:={v2(e-h)}) (t:={e-1}) (by decide) (by decide) (by decide)',
                        f'        (by decide) (by decide) q{e}'])
    else:src[-1]='    simp only [List.not_mem_nil] at part'
    src.extend(['  rw [if_neg early] at part','  apply far (by omega)','  rcases part with low|cases',
                '  · exact cap w (by omega) low',
                '  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases',
                '  rcases cases with '+'|'.join('rfl' for _ in rare)])
    for e in rare:
        ps=spaced(R,h,e,L,k)
        src.append(f'  · exact capped w {ps} (by decide) (by decide) (by decide +kernel) (by decide)')
    src.extend(['',f'end A262922ShortOdd{R}',f'#print axioms A262922ShortOdd{R}.h2',''])
    (BASE/f'A262922ShortOdd{R}.lean').write_text('\n'.join(src),encoding='utf-8')
    print(R,len(short),len(rare))
if __name__=='__main__':
    for args in ((13,1,56,0),(11,3,66,4),(9,1,74,4)):produce(*args)
