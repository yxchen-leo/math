"""Check moving odd anchors for A000009 using integer arithmetic and export a witness.

The sibling unit_bridge_certificate.py supplies the existing coarse seed and
the earlier Lean-checked prefix. Place these two Python files side by side.
"""
from bisect import bisect_left, bisect_right
from itertools import combinations
from pathlib import Path
import argparse
import sys

here = Path(__file__).resolve().parent
research = here.parents[1] / '开放猜想' / 'A000009'
if not (here / 'unit_bridge_certificate.py').exists():
    sys.path.insert(0, str(research))
import unit_bridge_certificate as old

def ceildiv(x, y):
    return (x+y-1)//y

def make_pool(q):
    seed = old.COARSE_SEED
    low = 4*old.LOW
    values = [q[i] for i in seed]
    assert all(x%4 == 0 for x in values)
    assert all(max(a,b)%min(a,b) for a,b in combinations(values,2))
    bits = 1
    for x in values:
        bits |= bits << (x//4)
    width = old.INITIAL_HIGH-old.LOW+1
    assert ((bits >> old.LOW) & ((1<<width)-1)) == (1<<width)-1
    assert not ((bits>>(old.LOW-1))&1)
    assert sum(values)-4*old.INITIAL_HIGH == low
    indices = list(seed)
    caps = [4*old.INITIAL_HIGH]
    last = 15000
    candidates = [i for i in old.COARSE_TAIL if i<=last] + list(range(last+1,26501))
    for i in candidates:
        x = q[i]
        good = x%4 == 0 and x<=caps[-1]-low+4 and all(x%a for a in values)
        if i<=last: assert good
        if good:
            assert x>values[-1]
            assert x>low
            values.append(x)
            indices.append(i)
            caps.append(caps[-1]+x)
    return indices,values,caps

def options(q, four):
    for mask in range(8):
        chosen = [four[-1]]+[i for j,i in enumerate(four[:-1]) if (mask>>j)&1]
        yield sum(q[i] for i in chosen),chosen

def first_gap(q, odds, indices, values, caps, old_end):
    low = 4*old.LOW
    next_target = old_end+1
    starts = [ceildiv(1000*sum(q[i] for i in odds[t-3:t+1]),999) for t in range(3,len(odds))]
    begin = max(0,bisect_right(starts,next_target)-1)
    checked = []
    for j in range(begin,len(starts)-1):
        four = odds[j:j+4]
        bottom,top = next_target,starts[j+1]-1
        assert starts[j]<=bottom<=top
        assert all(max(q[i],q[k])%min(q[i],q[k]) for i,k in combinations(four,2))
        # If the least odd anchor is d, its smallest multiple divisible by 4 is 4d.
        count = bisect_left(values,4*q[four[0]])
        assert count>=len(old.COARSE_SEED)
        cap = caps[count-len(old.COARSE_SEED)]
        choices = list(options(q,four))
        first_hole = top+1
        for residue in range(4):
            x = bottom+(residue-bottom)%4
            for s,_ in sorted(choices):
                if s%4==residue and s+low<=x<=s+cap: x=s+cap+4
            if x<=top: first_hole=min(first_hole,x)
        checked.append((bottom,first_hole-1,four,count,cap))
        if first_hole<=top:
            assert count==len(indices)
            # The next step above cap has complement low-4, already proved absent
            # in the seed. Every tail term exceeds low. Larger possible targets
            # at this particular residue exceed the sum of the whole coarse pool.
            total=sum(values)
            assert total-cap==low
            assert total + sum(q[i] for i in four[:-1]) < first_hole
            for s,_ in choices:
                if s%4==first_hole%4: assert first_hole-s==cap+4 or first_hole-s>total
            return first_hole,checked
        next_target=top+1
    raise ValueError('Insufficient odd anchors to reach the first gap')

def witness(q, indices, caps, row, target):
    start,end,four,count,cap=row
    assert start<=target<=end
    low=4*old.LOW
    anchor_sum,chosen = next((s,c) for s,c in options(q,four)
                             if (target-s)%4==0 and low<=target-s<=cap)
    r=target-anchor_sum
    nseed=len(old.COARSE_SEED)
    for pos in reversed(range(nseed,count)):
        if r>caps[pos-nseed]:
            i=indices[pos]
            r-=q[i]
            chosen.append(i)
        assert low<=r<=caps[pos-nseed]
    r//=4
    prefix=[1]
    for i in old.COARSE_SEED:
        prefix.append(prefix[-1] | (prefix[-1]<<(q[i]//4)))
    for pos in reversed(range(nseed)):
        if not ((prefix[pos]>>r)&1):
            i=indices[pos]
            chosen.append(i)
            r-=q[i]//4
    assert r==0 and sum(q[i] for i in chosen)==target
    assert all(max(q[i],q[j])%min(q[i],q[j]) for i,j in combinations(chosen,2))
    return sorted(chosen)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=int)
    args=parser.parse_args()
    q=old.strict_partitions(31000)
    indices,values,caps=make_pool(q)
    old_end=old.BASELINE+4*old.HIGH+len(old.SWITCHES)
    odds=[i for i in range(5,len(q)) if q[i]%2]
    gap,rows=first_gap(q,odds,indices,values,caps,old_end)
    end=gap-1
    extra=27349
    jump=q[extra]
    bottom,_,last_four,_,_=rows[-1]
    assert jump%4==2 and 2*jump>values[-1]
    assert all(max(jump,q[i])%min(jump,q[i]) for i in last_four)
    assert 0<jump<=end-bottom+1
    extended=end+jump

    def routed_witness(t):
        if t<=end:
            return witness(q,indices,caps,next(r for r in rows if r[0]<=t<=r[1]),t)
        before=witness(q,indices,caps,rows[-1],t-jump)
        assert all(max(jump,q[i])%min(jump,q[i]) for i in before)
        assert sum(q[i] for i in before)+jump==t
        return sorted(before+[extra])

    print('previous full prefix',old_end)
    print('coarse terms, maximum index, upper endpoint',len(indices),indices[-1],caps[-1])
    print('sum of all coarse terms',sum(values))
    print('first four anchor indices',rows[0][2], 'coarse prefix length',rows[0][3])
    print('last four anchor indices',rows[-1][2], 'coarse prefix length',rows[-1][3])
    print('different anchor quartets',len(rows))
    print('four-anchor continuous upper bound',end)
    print('multiple of coarse upper endpoint',end/caps[-1])
    print('extended upper bound',extended,'using q(27349) =',jump)
    for t in [old_end+1,end-3,end-2,end-1,end,end+1,extended]:
        rep=routed_witness(t)
        print('sample',t,'number of terms',len(rep),'odd anchor indices',[i for i in rep if q[i]%2])
    if args.target is not None:
        if not old_end<args.target<=extended:parser.error('target must be in the newly covered range')
        print('witness indices',routed_witness(args.target))

if __name__=='__main__':
    main()
