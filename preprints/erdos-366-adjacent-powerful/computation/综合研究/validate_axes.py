"""Deterministic checks across the full height of the rotation search."""
import argparse
from array import array
from pathlib import Path
from math import gcd
from random import Random
import json
from time import monotonic

from axes import Rotating,plan,totals,digest,iroot,lower_priority
from search import totals as old_totals, plan as old_plan
from validate import sample_checks,independent


def one_axis(eng,e,seed):
    # Include thin ranges near both ends of the full height interval.
    G,H={3:(4,5),4:(3,5),5:(3,4)}[e]
    rnd=Random(seed)
    tile=array('Q')
    for i in range(32):
        if i<5:
            u,v=1,1
        else:
            u=rnd.randint(1,120)
            v=rnd.choice([1,2,3,5,7,11,13,15,17,19,23,26,29,30,35,42,70,101])
            while e==3 and (gcd(u,v)>1 or any(u%(j*j)==0 for j in range(2,u))):
                u+=1
        height=eng.hi//(u**G*v**H)
        top=iroot(height,e)
        low=max(u+(e>=4),v+(e>=5))
        if top<low:
            continue
        if i==0:
            a,b=low,min(low+65536,top)
        elif i==1:
            a,b=max(low,top-65536),top
        else:
            a=rnd.randint(low,top)
            b=min(top,a+8192)
        tile.extend([e,u,v,a,b])
    runs=[]
    for sign in (0,1):
        records=[]
        for cut in (1,2**32-1):
            v,h=eng.run(tile,0,eng.hi,sign,cut,True)
            records.append((v[:14]+v[15:],sorted(h)))
        assert records[0]==records[1]
        runs.append(records[0])
    return dict(e=e,seed=seed,lines=len(tile)//5,compared=runs)


def compare(eng,hi,lo):
    data=[]
    for s in (0,1):
        current=totals([[[],*eng.run(b,lo,hi,s,1400)] for b in plan(lo,hi,10**7,1400)])
        old=old_totals([[b,*eng.scan(b,lo,hi,s,1200)] for b in old_plan(hi)])
        for k in 'count excluded_zero rough sum_rough_lo sum_rough_hi square cube char_matches mixed hits'.split():
            assert current['stats'][k]==old['stats'][k],(k,current,old)
        assert current['witnesses']==old['witnesses']
        data.append(current)
    return dict(hi=hi,lo=lo,matched=data)


if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('--lib',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--power',type=int,default=36)
    p.add_argument('--y',type=int,default=32768)
    p.add_argument('--repeat',type=int,default=2000)
    a=p.parse_args()
    lower_priority()
    start=monotonic()
    eng=Rotating(a.lib,10**a.power,a.y)
    obj=dict(library=digest(a.lib),hi=eng.hi,y=eng.y,sizes=eng.sizes)
    print('initialized',obj,round(monotonic()-start,2),flush=True)
    obj['constructed']=sample_checks(eng,a.repeat,633)
    print('constructed',obj['constructed'],round(monotonic()-start,2),flush=True)
    obj['independent']=independent(eng)
    print('independent',obj['independent'],round(monotonic()-start,2),flush=True)
    obj['orientations']=[]
    for e in (3,4,5):
        result=one_axis(eng,e,20261200+e)
        obj['orientations'].append(result)
        print('orientation',e,result['lines'],result['compared'][0][0][0],round(monotonic()-start,2),flush=True)
    obj['comparison']=[]
    for lo,hi in [(0,10**11),(19369347,10**16+733),(0,10**20)]:
        o=compare(eng,hi,lo)
        obj['comparison'].append(o)
        print('same',lo,hi,o['matched'][0]['stats']['count'],round(monotonic()-start,2),flush=True)
    a.out.write_text(json.dumps(obj,indent=2)+'\n',encoding='utf8',newline='\n')
