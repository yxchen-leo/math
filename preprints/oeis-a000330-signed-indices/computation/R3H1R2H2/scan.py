"""Single-core, low priority search. Save only finished blocks and validated witnesses."""
from check import *
import json,hashlib,datetime
def search(args,fast=False):
    args=list(map(int,args))
    assert len(args)==9
    sources=['pyramid.c']+(['large.c'] if fast else [])
    program=large if fast else exe
    code=hashlib.sha256(b''.join((D/f).read_bytes() for f in sources)).hexdigest()
    label=' '.join(map(str,args))
    out=D/'ranges.jsonl'
    if out.is_file():
        for l in out.read_text(encoding='utf8').splitlines():
            row=json.loads(l)
            if row['args']==args and row['source']==code:
                print('already checked',label,flush=True)
                return row['hits']
    t=time.monotonic()
    stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
    print('start',label,stamp,flush=True)
    text=run(*args,0,program=program)
    hits=sorted(detected(text))
    dt=round(time.monotonic()-t,3)
    assert hits or 'done n=' in text
    record=dict(start=stamp,args=args,source=code,elapsed=dt,hits=hits,raw=text,
                sources=sources,binary=hashlib.sha256(program.read_bytes()).hexdigest())
    print('checked',dt,text.strip().splitlines()[-1],flush=True)
    if hits:
        print('VALIDATED',hits,flush=True)
        with (D/'witnesses.jsonl').open('a',encoding='utf8') as f:print(json.dumps(record),file=f)
    with out.open('a',encoding='utf8') as f:print(json.dumps(record),file=f)
    return hits
if __name__=='__main__':
    assert __debug__
    fast=sys.argv[1:2]==['large']
    if fast:del sys.argv[1]
    if len(sys.argv)>1 and sys.argv[1]=='list':
        for row in (D/sys.argv[2]).read_text(encoding='utf8').splitlines():
            if not row.strip() or row.startswith('#'):continue
            if search(row.split(),fast):break
    else:search(sys.argv[1:],fast)
