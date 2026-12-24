"""Audit completed log entries, check witnesses again and merge contiguous intervals."""
from check import *
from collections import defaultdict
import json,hashlib
summary=defaultdict(list)
stats=defaultdict(lambda:dict(blocks=0,elapsed=0.,classes=0,squares=0,hits=[]))
traces={}
for line in (D/'ranges.jsonl').read_text(encoding='utf8').splitlines():
    v=json.loads(line)
    files=tuple(v.get('sources',['pyramid.c']))
    assert files in [('pyramid.c',),('pyramid.c','large.c')]
    if files not in traces:
        traces[files]=hashlib.sha256(b''.join((D/f).read_bytes() for f in files)).hexdigest()
    assert traces[files]==v['source']
    n,a,b,j,k,p,q,x,y=v['args']
    r=v['raw']
    hits=detected(r)
    assert json.loads(json.dumps(sorted(hits)))==v['hits']
    s=stats[n]
    s['elapsed']+=v['elapsed']
    s['hits']+=v['hits']
    if 'done n=' not in r:
        assert hits
        continue
    assert f'done n={n} t={a}..{b} p={p}..{q} j={j}..{k} A={x}..{y} ' in r
    for label in ['classes','squares']:
        s[label]+=int(re.search(label+r'=(\d+)',r)[1])
    s['blocks']+=1
    if not hits:
        summary[n,j,k,p,q,x,y].append((a,b))
for n,s in sorted(stats.items()):
    print(f"{n}  {s['blocks']} completed blocks  {s['elapsed']:.1f} s  {s['classes']:,} signed classes  {s['squares']:,} square tests")
    print("verified hits",s['hits'])
for key,intervals in sorted(summary.items()):
    n,j,k,p,q,x,y=key
    merged=[]
    for a,b in sorted(intervals):
        if not merged or merged[-1][1]+1<a:merged.append([a,b])
        else:merged[-1][1]=max(b,merged[-1][1])
    print(f"{n}  j {j}..{k}  Pmax {p}..{q}  A {x}..{y}  no hit for t",', '.join(f"{a}..{b}" for a,b in merged))
