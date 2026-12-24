"""Package adjacent Lean certificates. All theorems call the kernel checker."""
from a262922_phase_cert import BASE,produce
from csv import DictReader
from sys import argv
def write(lo,hi,cost=8000):
    rows={int(d['R']):d for d in DictReader((BASE/'A262922_Phase_Plan.csv').open(encoding='utf8'))}
    stem=f'A262922EvenSet{hi}'
    file=BASE/(stem+'.lean')
    head=['import A262922PhaseExclusion','import A262922PhaseLink','open A262922PhaseTree A262922PhaseLink','set_option maxRecDepth 32768','set_option maxHeartbeats 0','set_option Elab.async false','']
    cert=[];attach=[]
    for R in range(lo,hi+1,2):
        d=rows[R]
        h,k,t=[int(d[w]) for w in ('h','k','depth')]
        S=produce(R,h,k,t,cost,False)
        cert.append(S[S.index('namespace '):S.index('#print axioms')])
        attach.append(f"""theorem r{R} (u T N : ℕ) : ¬ Witness {R} u T N :=
  excludes (h:={h}) (k:={k}) (t:={t}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) A262922Phase{R}.phase{R}
""")
    select=[f'namespace {stem}', 'open A262922PeriodLift A262922PhaseExclusion','']+attach
    rc=' ∨ '.join(f'R={r}' for r in range(lo,hi+1,2))
    select+=[f'theorem checked (R : ℕ) (rl : {lo}≤R) (rh : R≤{hi}) (ev : 2∣R) :',
      '    ∀ u T N, ¬ Witness R u T N := by',
      '  rcases (show '+rc+' by omega) with '+'|'.join(['rfl']*len(cert))]
    select.extend('  · exact r'+str(r) for r in range(lo,hi+1,2))
    select+=['','end '+stem,'',f'#print axioms {stem}.checked\n']
    file.write_text('\n'.join(head+cert+select),encoding='utf-8')
    print(stem,file.stat().st_size,flush=True)

if __name__=='__main__':
    lo,step,hi=map(int,argv[1:4])
    for x in range(lo,hi+1,step):write(x,min(hi,x+step-2))
