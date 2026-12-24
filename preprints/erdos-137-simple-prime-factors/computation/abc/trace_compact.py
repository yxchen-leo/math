#!/usr/bin/env python3
"""Read a few proof terms and their syntactic dependencies from the 4.33.1 export.

This supplements kernel checking. It is a format-specific inspection tool.
Every displayed edge is a constant occurrence in the source declaration's
value, never an inference based on the names of the Lean files.
"""
from array import array
from collections import deque
import argparse
import hashlib
import json
from pathlib import Path
from compare_exports import TARGET, PERMITTED, LEAN, ensure

OBJ='21eff3227150324326bec1a8a2b1762d9bc6097842ea2a019fe56ea5d25de949'
ROOT='OMA.solution'
ABC='OAI.NumberTheory.ABC.abc'
E='E137Proof.Elementary.'
PLAN={ROOT:E+'solution',
      E+'solution':[E+'fixed_of_uniform',E+'many'],
      E+'many':[E+'uniform_of_abc',ABC],
      E+'many_high':[E+'high',ABC]}

def trace(path):
    names=['']
    offsets=array('I')
    decl={}
    axioms=[]
    digest=hashlib.sha256()
    size=0
    ensure(path.stat().st_size==922726921,'expected the pinned Compact433 export')
    with path.open('rb') as stream:
        for line in stream:
            digest.update(line)
            pos=size
            size+=len(line)
            if b'"ie":' in line:
                offsets.append(pos)
                continue
            if line.startswith((b'{"in":',b'{"str":',b'{"num":')):
                t=json.loads(line)
                v=t['str'] if 'str' in t else t['num']
                parent=names[v['pre']]
                ensure(t['in']==len(names),'unordered name')
                names.append((parent+'.' if parent else '')+str(v.get('str',v.get('i'))))
            elif line.startswith((b'{"thm":',b'{"defn":',b'{"opaque":',b'{"axiom":')):
                kind,d=next(iter(json.loads(line).items()))
                n=names[d['name']]
                if kind=='axiom':
                    axioms.append(n)
                    continue
                if n in [ROOT,ABC,TARGET,'ABC.abc','sorryAx'] or 'E137Proof.' in n:
                    ensure(n not in decl and 'value' in d,'missing body or duplicate declaration')
                    decl[n]={'kind':kind,'type':d['type'],'value':d['value']}
            elif pos==0:
                ensure(json.loads(line)['meta']['lean']['githash']==LEAN,'compiler mismatch')
        ensure(digest.hexdigest()==OBJ,'object digest mismatch')
        ensure(sorted(axioms)==sorted(PERMITTED),'unexpected axioms')
        ensure(not set([TARGET,'ABC.abc','sorryAx']).intersection(decl),'unexpected placeholder')
        for n in [*PLAN,ABC,E+'fixed_of_uniform',E+'uniform_of_abc',E+'high']:
            ensure(decl[n]['kind']=='thm','not a proved theorem '+n)

        def get(i):
            stream.seek(offsets[i])
            obj=json.loads(stream.readline())
            ensure(obj.pop('ie')==i and len(obj)==1,'expression offset')
            return next(iter(obj.items()))

        def simple(i):
            kind,x=get(i)
            if kind=='const':
                ensure(x['us']==[],'expected monomorphic theorem')
                return names[x['name']]
            ensure(kind=='app' and max(x['fn'],x['arg'])<i,'expected a direct application')
            return [simple(x['fn']),simple(x['arg'])]

        apps={}
        for name,expected in PLAN.items():
            term=simple(decl[name]['value'])
            ensure(term==expected,'different proof term '+name)
            apps[name]={**decl[name],'term':term}

        # Only bodies are followed. Types below binders are unnecessary for
        # the positive dependency paths reported here.
        def edges(n):
            stack=[decl[n]['value']]
            seen=set()
            refs={}
            while stack:
                i=stack.pop()
                if i in seen:continue
                seen.add(i)
                kind,x=get(i)
                if kind=='const':
                    k=names[x['name']]
                    if k in decl:
                        refs.setdefault(k,i)
                elif kind=='app': stack.extend([x['arg'],x['fn']])
                elif kind=='letE': stack.extend([x['value'],x['body']])
                elif kind=='lam': stack.append(x['body'])
                elif kind=='proj': stack.append(x['struct'])
                else:ensure(kind in ['forallE','sort','bvar','natVal','strVal'],'unknown expression '+kind)
            return refs
        queue=deque([ROOT])
        incoming={ROOT:None}
        while queue:
            name=queue.popleft()
            if name==ABC:continue
            for dest,i in sorted(edges(name).items()):
                if dest not in incoming:
                    incoming[dest]=(name,i)
                    queue.append(dest)
        paths={}
        for end in [ABC]+[E+s for s in ['fixed_of_uniform','supply','low','high','Sextic.lower',
                                          'Sextic.identity','Sextic.gcd_bound']]:
            cur=end
            hops=[]
            while cur!=ROOT:
                ensure(cur in incoming,'missing body path to '+cur)
                prev,i=incoming[cur]
                hops.append({'from':prev,'body':decl[prev]['value'],'const_expr':i,'to':cur})
                cur=prev
            paths[end]=list(reversed(hops))
    return {'object_sha256':OBJ,'axioms':sorted(axioms),'applications':apps,
            'abc_theorem':decl[ABC],'selected_paths':paths}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('export',type=Path)
    p.add_argument('--check',type=Path,help='compare with the given report')
    a=p.parse_args()
    report=trace(a.export)
    if a.check:
        ensure(report==json.loads(a.check.read_bytes()),'different trace')
        print('Checked four proof terms and',len(report['selected_paths']),'syntactic dependency paths.')
    else:
        print(json.dumps(report,indent=2,ensure_ascii=False))

if __name__=='__main__':
    main()
