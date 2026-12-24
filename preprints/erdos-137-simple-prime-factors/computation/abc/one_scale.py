#!/usr/bin/env python3
"""Extract a single-file seven-shift application of one finite-list bound."""
from pathlib import Path
import argparse
import compact

SOURCE=Path(__file__).resolve().parent

def take(s,before,after):
    start=s.index(before)
    return s[start:s.index(after,start+1)].rstrip()

def make(formal=True):
    base=compact.make()
    first='import FormalConjectures.ErdosProblems.«137»' if formal else 'import Mathlib'
    scale=(SOURCE/'ScaleEnd137.lean').read_text(encoding='utf-8')
    headings=[s for s in scale.splitlines() if s.startswith('import OAI.')]
    out=[first+'\n'+'\n'.join(headings),
         take(base,'-- Problem:', '/-!').replace(
             '-- Audit copy, requires an additional verified dependency.',
             '-- Alternative proof using a single scale of the finite-list theorem.'),
         'namespace E137Proof\n\n'+take(base,'def Goal : Prop :=','def FiniteABC')+
         '\n\nend E137Proof',
         take(base,'namespace '+compact.R2+'\n',compact.extract('ChooseBound')[:100])]
    # Preserve the two credited R2 excerpts and every low-range argument.
    out.extend(compact.extract(k) for k in ['ChooseBound','ChooseUpper','ChooseMany'])
    seven=compact.extract('Seven')
    out.append(take(seven,'namespace E137Proof.Elementary','lemma integer_abc')+
               '\n\nend Sextic\nend E137Proof.Elementary')
    out.append(compact.extract('Rows'))
    out.append(take(compact.extract('High'),'namespace E137Proof.Elementary',
                    'lemma seven_lower')+'\n\nend E137Proof.Elementary')
    unif=compact.extract('Uniform')
    out.append(take(unif,'namespace E137Proof.Elementary','theorem uniform_of_abc')+'\n\n'+
               take(unif,'lemma eventually_bound','theorem elementary_of_abc')+'\n\nend E137Proof.Elementary')
    out.append(compact.extract('ExplicitHigh137'))
    out.append(scale[scale.index('/-!'):].strip())
    decl='type_of% @'+compact.PID if formal else 'E137Proof.Goal'
    out.append('theorem OMA.solution : '+decl+' := by\n  exact E137Proof.OneScale.solution')
    roots=['E137Proof.OneScale.'+x for x in ['one_scale','bounded','one_power','many','solution']]
    roots.append('OMA.solution')
    out.append('\n'.join('#print axioms '+k for k in roots))
    out[1]=out[1]+'\n\n/-! # Erdős 137 from a single finite-list scale at defect 1/9 -/'
    rest='\n\n'.join(out[2:]).replace('/-!', '/-')
    rest=rest.replace('by gcongr <;> norm_num','by gcongr; all_goals norm_num')
    result='\n\n'.join([*out[:2],rest])+'\n'
    for k in ['FiniteABC','OAI.NumberTheory.ABC.Main','Effective.Main','OAI.NumberTheory.ABC.abc',
              'Rational.Reduction','Rational.Deduction','H1Finish.polynomial']:
        if k in result:raise ValueError('unwanted ingredient '+k)
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--standalone',action='store_true')
    args=p.parse_args()
    data=make(not args.standalone).encode()
    args.output.write_bytes(data)
    print(len(data),'bytes')
