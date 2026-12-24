"""Recheck a complete bulk archive, including deferred cubic forms.

The answer stream is PARI data. Its completeness rests on the recorded
computation. Every deferred equation must additionally have a replayable
unit certificate or a separately saved PARI answer. No binary dependencies
are required to run the checker on an already computed archive.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import sys
from audit_cases import HERE, OLD, digest, evaluate
from solve_cases import verify, drop_priority
import unit_cases


def read_obj(path):
    return json.loads(path.read_bytes())


def check_source(cfg,head,cas,ans,out):
    assert head['cases']==digest(cas)
    assert out['compressed']==digest(ans)
    for name,h in cfg['sources'].items():
        assert h==digest((OLD if name=='descent.py' else HERE)/name)
    assert digest(HERE/'solve_cases.py')==head['solver']
    if 'exchange' in head:
        assert digest(HERE/'stream_bulk.py')==head['script']
        assert digest(HERE/'stream_probe.py')==head['exchange']
        assert 0<=head['prefix']*head['batch']<=cfg['counts']['passed']+head['batch']-1
        if head['prefix']:
            assert head['prior']['script']==digest(HERE/'bulk.py')
            for k in ('cases','batch','gp','res','solver','base'):
                assert head['prior'][k]==head[k]
    else:
        assert digest(HERE/'bulk.py')==head['script']
    assert digest(OLD/'descent.py')==head['base']
    assert digest(HERE/'residue.gp')==head['res']


def check_shape(row,cfg,sf):
    A,B,d,R,F,G,Q=row
    assert cfg['first']<=A<=cfg['last'] and B>0 and d in (1,2)
    assert R>0 and B%R==0 and R*R%B==0 and sf[A*R]
    assert A*R<=cfg['S'] or A**3*B**2<=cfg['D']
    assert A*R>cfg['omit_S'] and A**3*B**2>cfg['omit_D']
    assert d==1 and B%2 or d==2 and A%8==7
    assert len(F)==len(G)==4 and len(Q)==3 and (2//d)%gcd(*F)==0
    f0=2 if A%4==3 else 1
    assert 1<=Q[0]<=Q[2] and abs(Q[1])<=Q[0]
    assert 4*Q[0]*Q[2]-Q[1]**2==4*A//(f0*f0)
    for x in range(-3,4):
        assert evaluate(F,x,1)**2+A*evaluate(G,x,1)**2==4*d*B*evaluate(Q,x,1)**3


def audit(args):
    if args.gentle:drop_priority()
    cas,ans=args.cases,args.answers
    cfg=read_obj(cas.with_suffix('.json'))
    out=read_obj(ans.with_suffix('.json'))
    head=out['header']
    check_source(cfg,head,cas,ans,out)
    nmax=max(cfg['S'],isqrt(cfg['D']))
    sf=bytearray([1])*(nmax+1)
    for j in range(2,isqrt(nmax)+1):
        u=j*j
        sf[u::u]=bytes(nmax//u)
    count=Counter()
    sup=Counter()
    points=set()
    direct_hits,other_hits=set(),set()
    unknown=[]
    all_deferred=[]
    certs,standalone={},{}
    h1,h2=sha256(),sha256()
    nd=0
    with gzip.open(cas,'rb') as f, gzip.open(ans,'rb') as g:
        for i,(a,b) in enumerate(zip(f,g,strict=True)):
            h1.update(a)
            h2.update(b)
            row=json.loads(a)
            check_shape(row,cfg,sf)
            if row[0]**3*row[1]**2<=cfg['D']:nd+=1
            item=json.loads(b)
            if item is None:
                all_deferred.append(i)
                if (args.folder/f'u{i:08}.gz').exists():
                    certs[str(i)]=unit_cases.record(args.folder,i,row)
                elif (args.folder/f'd{i:08}.json').exists():
                    path=args.folder/f'd{i:08}.json'
                    data=read_obj(path)
                    assert data['index']==i and data['row']==row and data['gp']==head['gp']
                    verify(row,data['result'],sup,points,other_hits)
                    standalone[str(i)]=digest(path)
                else:
                    unknown.append(i)
            else:
                assert item[2][0] in range(4) and item[0]<=head['level']
                verify(row,item,count,points,direct_hits)
    assert h1.hexdigest()==cfg['records_sha'] and h2.hexdigest()==out['answers_sha']
    assert all_deferred==out['deferred'] and count==out['counts']
    assert [list(z) for z in sorted(direct_hits)]==out['hits']
    assert cfg['counts']['passed']==count['forms']+len(all_deferred)
    assert len(all_deferred)==len(certs)+len(unknown)+sup['forms']
    report={k:cfg[k] for k in ('first','last','S','D','omit_S','omit_D')}
    report.update(forms=cfg['counts']['passed'],forms_within_D=nd,
                  forms_above_D=cfg['counts']['passed']-nd,
                  first_pass=dict(count),units=len(certs),direct=dict(sup),
                  roots=count['roots']+sup['roots'],unique_normalized=len(points),
                  hits=sorted(direct_hits | other_hits),missing=unknown,
                  cases_sha=h1.hexdigest(),answers_sha=h2.hexdigest(),
                  unit_checker=digest(HERE/'unit_sieve.py'),
                  case_checker=digest(HERE/'unit_cases.py'),auditor=digest(Path(__file__)))
    print(json.dumps(report,indent=2))
    if unknown:
        raise SystemExit('Incomplete proof archive')
    if args.save:
        report.update(unit_files=certs,direct_files=standalone)
        args.save.write_text(json.dumps(report,indent=2)+'\n',encoding='ascii',newline='\n')


if __name__=='__main__':
    if not __debug__:sys.exit('Assertions are required')
    sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser()
    for key in ('cases','answers','folder'):
        p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--save',type=Path)
    p.add_argument('--gentle',action='store_true')
    audit(p.parse_args())

