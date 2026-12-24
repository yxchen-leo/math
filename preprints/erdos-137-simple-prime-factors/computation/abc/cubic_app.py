#!/usr/bin/env python3
"""Reproduce the four-shift application with a single cubic family."""
from pathlib import Path
import argparse
import compact
from one_scale import take

FILES=['CubicLow137','CubicHigh137','CubicList137']
ROOTS=['E137Proof.Cubic.'+s for s in ['quotient_count','quotient_small','low','identity','product_four',
                                       'high','cubic_list','of_list','many_of_input','many','solution']]+['OMA.solution']

def make(formal=True,pair_roots=None):
    paired=pair_roots is not None
    modules=(['PairGap137','PairCount137','PairBound137','PairLow137','PairHigh137','PairList137']
             if paired else FILES)
    base=compact.make()
    list_proof=compact.text(modules[-1])
    first='import FormalConjectures.ErdosProblems.«137»' if formal else 'import Mathlib'
    out=[first+'\n'+'\n'.join(s for s in list_proof.splitlines() if s.startswith('import OAI.')),
         take(base,'-- Problem:', '/-!').replace(
             '-- Audit copy, requires an additional verified dependency.',
             '-- Three shifts. A square family at defect 1/64. Requires external results.' if paired else
             '-- Four shifts. A single cubic family at defect 1/30. Requires external results.'),
         'namespace E137Proof\n\n'+take(base,'def Goal : Prop :=','def FiniteABC')+
         '\n\nend E137Proof',
         take(base,'namespace '+compact.R2+'\n',compact.extract('ChooseBound')[:100])]
    close='\n\nend E137Proof.Elementary'
    choose=compact.extract('ChooseBound')
    out.append(take(choose,'/-!', 'def degree')+'\n\n'+take(choose,'def small','lemma two_le_ratio')+close)
    many=compact.extract('ChooseMany')
    out.append(take(many,'namespace E137Proof.Elementary','theorem supply')+'\n\n'+
               take(many,'-- Adapted via','theorem low')+close)
    out.append(compact.extract('SixRatio137'))
    out.append('namespace E137Proof.Elementary\nopen UniqueFactorizationMonoid\n\n'+
               take(compact.extract('Seven'),'lemma rad_mono','lemma primitive_of_add')+close)
    rows=compact.extract('Rows')
    out.append(take(rows,'namespace E137Proof.Elementary','lemma upper_four')+close)
    uniform=compact.extract('Uniform')
    out.append(take(uniform,'namespace E137Proof.Elementary','theorem uniform_of_abc')+'\n\n'+
               take(uniform,'lemma eventually_bound','theorem elementary_of_abc')+close)
    if paired:
        out.append(take(compact.extract('CubicLow137'),'namespace E137Proof.Cubic','lemma quotient_small')+
                   '\n\nend E137Proof.Cubic')
    out.extend(compact.extract(m) for m in modules)
    prop='type_of% @'+compact.PID if formal else 'E137Proof.Goal'
    conclusion='E137Proof.Pairs.solution' if paired else 'E137Proof.Cubic.solution'
    out.append('theorem OMA.solution : '+prop+' := by\n  exact '+conclusion)
    out.append('\n'.join('#print axioms '+k for k in (pair_roots or ROOTS)))
    out[1]+= ('\n\n/-! # Erdős 137 via three shifts, decreasing gaps and a square family -/' if paired else
              '\n\n/-! # Erdős 137 via four shifts, a fixed parameter and a single cubic family -/')
    rest='\n\n'.join(out[2:]).replace('/-!', '/-')
    result='\n\n'.join([*out[:2],rest])+'\n'
    for term in ['FiniteABC','OAI.NumberTheory.ABC.Main','OAI.NumberTheory.ABC.abc','Effective.Main',
                 'Rational.Reduction','Rational.Deduction','H1Finish.polynomial','Sextic.',('Cubic.cubic_list' if paired else 'SquareList')]:
        if term in result:raise ValueError('unwanted ingredient '+term)
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--standalone',action='store_true')
    a=p.parse_args()
    data=make(not a.standalone).encode()
    a.output.write_bytes(data)
    print(len(data),'bytes')
