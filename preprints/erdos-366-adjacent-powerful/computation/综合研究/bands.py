"""Slice disjoint parameter bands from consecutive calls to ideal_cases.py.

Recomputes both original record hashes and verifies the smaller D file as
an ordered substream. A band consists of Slo<S<=Shi with D>10^13.
"""
import argparse,json,gzip,hashlib
from pathlib import Path
from contextlib import ExitStack
from bisect import bisect_left


def main(a):
    assert a.limits and a.limits==sorted(set(a.limits))
    folder=a.folder
    sources=[folder/(s+'.gz') for s in a.input]
    cfg=[json.loads(p.with_suffix('.json').read_bytes()) for p in sources]
    assert cfg[0]['first']==1 and cfg[-1]['last']>=a.limits[-1]
    assert all(x['last']+1==y['first'] for x,y in zip(cfg,cfg[1:]))
    head=cfg[0]
    assert all(all(x[k]==head[k] for k in ('D','S','omit_D','omit_S','sources')) for x in cfg)
    lo=head['omit_S']
    assert lo<a.limits[0] and a.limits[-1]<=head['S']
    starts=[lo]+a.limits[:-1]
    dest=[folder/('S'+str(h)+'.gz') for h in a.limits]
    for p in dest:
        assert p not in sources
    have=folder/(a.compare+'.gz')
    hcfg=json.loads(have.with_suffix('.json').read_bytes())
    assert hcfg['D']==head['D'] and hcfg['omit_S']==lo==hcfg['S']
    assert hcfg['omit_D']==head['omit_D'] and hcfg['sources']==head['sources']
    assert hcfg['first']==1 and hcfg['last']**3>=head['D']
    n=len(dest)
    tot=[0]*n
    sums=[hashlib.sha256() for _ in range(n)]
    cases=[]
    check=hashlib.sha256()
    m=large=0
    with ExitStack() as stack:
        for p in dest:
            out=stack.enter_context(p.with_suffix('.part').open('wb'))
            cases.append(stack.enter_context(gzip.GzipFile(filename='',mode='wb',fileobj=out,mtime=0)))
        old=stack.enter_context(gzip.open(have,'rb'))
        for f,desc in zip(sources,cfg,strict=True):
            sha=hashlib.sha256()
            count=0
            with gzip.open(f,'rb') as src:
                for line in src:
                    sha.update(line)
                    count+=1
                    A,B,d,R,F,G,Q=json.loads(line)
                    assert desc['first']<=A<=desc['last'] and A*R>lo
                    if A**3*B**2<=head['D']:
                        m+=1
                        assert next(old)==line
                        check.update(line)
                        continue
                    i=bisect_left(a.limits,A*R)
                    if i==n:
                        large+=1
                    else:
                        cases[i].write(line)
                        sums[i].update(line)
                        tot[i]+=1
            assert sha.hexdigest()==desc['records_sha'] and count==desc['counts']['passed']
            print(f.name,count,m,tot,large,flush=True)
        assert old.read()==b'' and m==hcfg['counts']['passed']
        assert check.hexdigest()==hcfg['records_sha']
    for i,p in enumerate(dest):
        h=dict(S=a.limits[i],D=head['D'],omit_S=starts[i],omit_D=head['D'],
               first=1,last=a.limits[i],sources=head['sources'],counts=dict(passed=tot[i]),
               records_sha=sums[i].hexdigest(),input_streams=[s['records_sha'] for s in cfg],
               substream=hcfg['records_sha'],selector=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        p.with_suffix('.part').replace(p)
        p.with_suffix('.json').write_text(json.dumps(h,indent=2)+'\n',encoding='ascii',newline='\n')


if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--folder',type=Path,required=True)
    p.add_argument('--input',nargs='+',default=['ideal613a','ideal613b'])
    p.add_argument('--compare',default='ideal13')
    p.add_argument('--limits',nargs='+',type=int,default=[125000,150000,200000,250000,500000,1000000])
    main(p.parse_args())
