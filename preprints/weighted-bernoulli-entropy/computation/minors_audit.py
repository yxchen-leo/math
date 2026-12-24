"""Read the representatives printed by minors.c and use second_curvature.
For m<=6 also compare *all* histograms against the primary traversal.
For m=7 give all four files on the command line (or a one-part output).
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from second_curvature import verify, cells
from second_enumeration import blocks

HERE=Path(__file__).resolve().parent


def count(m,paths):
    theory=json.loads((HERE/'data'/f'entropy-{m}.json').read_bytes())
    table=theory['by_multiplicity']
    target=[table[','.join(map(str,c))] for c in blocks(m)]
    source=None
    if m<=6:
        with (HERE/'data'/f'fibers-{m}.txt').open('r',encoding='ascii') as f:
            next(f)
            source={tuple(sorted(cells(tuple(map(int,line.split()))).items())) for line in f}
    summary=[]
    seen=set()
    tally=Counter()
    equal=done=0
    for path in paths:
        with path.open(encoding='ascii') as f:
            head=json.loads(next(f))
            index=head['part']
            assert index not in seen and head['m']==m and head['parts']==len(paths)
            seen.add(index)
            assert head['blocks']==target and head['flats']==theory['flats']
            assert head['by_rank']==theory['by_rank']
            digest=hashlib.sha256()
            n=0
            for row in f:
                w=tuple(map(int,row.split()))
                assert len(w)==m and 0<w[0] and tuple(sorted(w))==w
                if source is not None:
                    source.remove(tuple(sorted(cells(w).items())))
                digest.update((' '.join(map(str,w))+'\n').encode('ascii'))
                if w[0]!=w[-1]:
                    verify(w,tally)
                    done+=1
                else:
                    equal+=1
                n+=1
                if n%50000==0:
                    print('checked',m,index,n,flush=True,file=sys.stderr)
            assert n==head['histograms']
            summary.append(dict(part=index,histograms=n,representativesSha256=digest.hexdigest()))
    assert not source and seen==set(range(len(paths))) and equal==1
    return dict(m=m,flats=theory['flats'],histograms=equal+done,
                excess_strict=done,equal=equal,rank_and_multiplicity_agree=True,
                complete_histogram_sets_compared=m<=6,
                intervals_by_denominator=dict(sorted(tally.items())),parts=summary)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not use -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int,choices=range(1,8))
    p.add_argument('path',type=Path,nargs='+')
    opts=p.parse_args()
    print(json.dumps(count(opts.m,opts.path),indent=2))
