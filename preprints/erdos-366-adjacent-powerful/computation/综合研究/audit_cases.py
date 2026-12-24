"""Audit the archived forms, all reported integral roots and the older range.
Standard library only. Solving the Thue equations is a separate operation.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import argparse
import gzip
import json
import sys

HERE=Path(__file__).resolve().parent
OLD=HERE.parent


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def evaluate(F,x,y):
    return sum(v*x**(len(F)-1-i)*y**i for i,v in enumerate(F))


def orbit(F,G,Q,sol):
    # Negating F negates both variables in its solutions.
    def act(P,s,w):
        return tuple(x*s*(w if i&1 else 1) for i,x in enumerate(P))
    return min((act(F,s,w),act(G,t,w),act(Q,1,w),
                tuple(sorted((s*x,s*w*y) for x,y in sol)))
               for s,t,w in product((1,-1),repeat=3))


def prior():
    result=set()
    for name in ('thue','support'):
        path=OLD/(name+'.jsonl')
        meta=json.loads(path.with_suffix('.json').read_bytes())
        assert digest(path)==meta['digest']
        with path.open('rb') as f:
            for line in f:
                A,B,d,F,G,Q,sol=json.loads(line)
                result.add((A,B,d,*orbit(F,G,Q,sol)))
    return result


def run(args):
    cas=args.cases
    ans=args.answers
    cfg=json.loads(cas.with_suffix('.json').read_bytes())
    out=json.loads(ans.with_suffix('.json').read_bytes())
    assert out['header']['input_sha']==digest(cas)
    assert out['compressed_sha']==digest(ans)
    for name,h in cfg['sources'].items():
        assert h==digest((OLD if name=='descent.py' else HERE)/name)
    assert digest(HERE/'solve_cases.py')==out['header']['script']
    assert digest(HERE/'residue.gp')==out['header']['gp_script']
    S,D=cfg['S'],cfg['D']
    # A*rad(B) <= sqrt(D) if A^3 B^2 <= D
    top=max(isqrt(D),S)
    sf=bytearray([1])*(top+1)
    for j in range(2,isqrt(top)+1):
        for k in range(j*j,top+1,j*j):
            sf[k]=0
    old=prior() if args.compare else set()
    common=set()
    h1=sha256()
    h2=sha256()
    got=set()
    samples=set()
    counters=Counter()
    extra=Counter()
    nd=0
    with gzip.open(cas,'rb') as f, gzip.open(ans,'rb') as g:
        for a,b in zip(f,g,strict=True):
            h1.update(a)
            h2.update(b)
            A,B,d,R,F,G,Q=json.loads(a)
            level,roots,info=json.loads(b)
            kind=info[0]
            assert level in range(8) and kind in range(5)
            assert A>=cfg['first'] and A<=cfg['last'] and B>0 and d in (1,2)
            assert R>0 and B%R==0 and R*R%B==0 and sf[A*R]
            assert A*R<=S or A**3*B*B<=D
            assert A*R>cfg['omit_S'] and A**3*B*B>cfg['omit_D']
            assert d==1 and B%2 or d==2 and A%8==7
            assert len(F)==len(G)==4 and len(Q)==3 and (2//d)%gcd(*F)==0
            f0=2 if A%4==3 else 1
            assert 1<=Q[0]<=Q[2] and abs(Q[1])<=Q[0]
            assert 4*Q[0]*Q[2]-Q[1]**2==4*A//(f0*f0)
            # Homogeneous sextics, compared at seven distinct points.
            for x in range(-3,4):
                assert evaluate(F,x,1)**2+A*evaluate(G,x,1)**2==4*d*B*evaluate(Q,x,1)**3
            if A**3*B**2<=D:
                nd+=1
            if args.compare and (A*R<=10000 or A**3*B**2<=10**10):
                key=(A,B,d,*orbit(F,G,Q,roots))
                assert key in old and key not in common,key
                common.add(key)
            counters['forms']+=1
            counters[('reducible','nonprincipal','indexed','index_fallback','direct')[kind]]+=1
            counters['retries']+=level
            counters['with_roots']+=bool(roots)
            counters['roots']+=len(roots)
            extra['max_retry']=max(extra['max_retry'],level)
            if kind in (1,2):
                records=info[1]
                if kind==1:
                    assert not roots and all(h>1 for h,*_ in records)
                else:
                    assert any(h==1 for h,*_ in records) and 1<=info[2]<=info[3]
                for h,l,p,n in records:
                    if h==1:
                        counters['principal_ideals']+=1
                        assert (l,p,n)==(0,0,0)
                    else:
                        counters['nonprincipal_ideals']+=1
                        assert l>1 and p>l and h%l==0 and p%l==1 and 0<n<=128
                        extra['max_auxiliary_prime']=max(extra['max_auxiliary_prime'],p)
                        extra['max_character_order']=max(extra['max_character_order'],l)
            assert len(roots)==len(set(map(tuple,roots)))
            for x,y in roots:
                assert evaluate(F,x,y)==2//d
                w=abs(d*evaluate(G,x,y))
                assert w%2==0
                u=w//2
                v=d*evaluate(Q,x,y)
                m=B*v**3
                assert A*u*u+1==m and m>0
                if m<=1 or (m%2==0 and d==1):
                    continue
                item=(m-1,A,B,u,v)
                samples.add(item)
                if not u%A and not v%R:
                    got.add(item)
    assert h1.hexdigest()==cfg['records_sha'] and h2.hexdigest()==out['answers_sha']
    assert cfg['counts']['passed']==counters['forms'] and counters==out['counts']
    assert len(samples)==out['unique_normalized']
    assert [list(t) for t in sorted(got)]==out['hits']
    assert common==old
    stats=dict(S=S,D=D,prior_forms_and_root_sets=len(common),forms=counters['forms'],
               forms_within_D=nd,forms_above_D=counters['forms']-nd,
               solutions=len(samples),roots=counters['roots'],hits=len(got),extra=dict(extra),
               answers_sha=h2.hexdigest(),cases_sha=h1.hexdigest())
    report=json.dumps(stats,indent=2)
    if args.save:
        args.save.write_text(report+'\n',encoding='utf8',newline='\n')
    print(report)


if __name__=='__main__':
    if not __debug__:
        sys.exit('Assertions are required')
    p=argparse.ArgumentParser()
    p.add_argument('--cases',type=Path,required=True)
    p.add_argument('--answers',type=Path,required=True)
    p.add_argument('--compare',action='store_true')
    p.add_argument('--save',type=Path)
    run(p.parse_args())
