"""Exact checks of a mod-4 routing certificate after any two forbidden coarse terms.

Run with Python 3, with routing_data.json in the same directory. To construct a
witness as well, use --target N and optionally --forbid 36 71 (partition indices).
"""
from argparse import ArgumentParser
from itertools import combinations
from math import isqrt
from pathlib import Path
import json

data = json.loads((Path(__file__).parent / 'routing_data.json').read_text())
seed, tail = data['seed'], data['tail']
coarse = seed + tail
anchors = ((65,), (23, 24, 52, 62))
units = ((31, 43), (32, 33, 40))
core = sum(anchors + units, ())


def strict_partitions(nmax):
    # E(x)*Q(x)=E(x^2). The signs below are coefficients of E(x),
    # from Euler's pentagonal theorem. This recurrence differs from the search.
    shifts = []
    k = 1
    while k * (3*k-1) // 2 <= nmax:
        sign = (-1)**k
        shifts.extend((s,sign) for s in (k*(3*k-1)//2,k*(3*k+1)//2) if s<=nmax)
        k += 1
    rhs = {2*s:e for s,e in shifts}
    q = [1]
    for n in range(1,nmax+1):
        value = rhs.get(n,0)
        for shift,sign in shifts:
            if shift>n: break
            value -= sign*q[n-shift]
        q.append(value)
    return q


q = strict_partitions(max(coarse))
def antichain(indices):
    v = sorted(q[i] for i in indices)
    return all(b%a != 0 for a,b in combinations(v,2))


def verify():
    assert data['removed']==2 and len(seed)==35 and len(tail)==1622
    assert all(i<j for i,j in zip(coarse,coarse[1:]))
    assert all(q[i]%4==0 for i in coarse)
    assert antichain(coarse)
    for branch in anchors:
        for toggle in units:
            assert antichain(branch+toggle)
            assert all(max(q[i],q[j])%min(q[i],q[j]) for i in coarse for j in branch+toggle)
    assert [sum(q[i] for i in v) for v in anchors+units] == [18200,18202,1950,1951]
    assert q[65]==175*q[23]
    # Each seed pair can be deleted: check all sums in the promised interval
    # directly, without using any recursion from the search for that interval.
    lo, hi = data['lo'], data['seedhi']
    window = (1 << (hi-lo+1))-1
    for bad in combinations(seed,2):
        bits = 1
        for i in seed:
            if i not in bad: bits |= bits << (q[i]//4)
        assert ((bits >> lo) & window) == window
    # With at most two deletions, previous eligible weights sum to at least
    # their total minus the sum of the two largest. This uniform budget suffices
    # even if the actual forbidden set depends on the target.
    previous = []
    for i in tail:
        w = q[i]//4
        assert w <= hi-lo+1-sum(previous[-2:])
        previous.append(w)
        hi += w
    hi -= sum(previous[-2:])
    assert hi==data['hi']
    # CRT hosts can be made to conflict with any prescribed subset of {36,71}.
    assert (q[36],q[71])==(4*167,32*1031)
    allowed = [p for p in range(5,2000) if p%8 in (5,7) and p not in (167,1031)
               and all(p%d for d in range(2,isqrt(p)+1))]
    assert all(any(q[i]%p==0 for p in allowed) for i in list(core)+coarse if i not in (36,71))
    # Replacement library for actual high hosts which are multiples of 18200.
    new_anchors = ((36,52,55,72),(25,63,71))
    new_units = ((40,47),(18,50))
    assert q[72]==256*q[25] and q[171]==79229676
    assert q[5931]==1296459672760550493784545998052603821619297056641937390400
    assert q[5931]%18200==0
    assert [sum(q[i] for i in group) for group in new_anchors+new_units]==[47980,47982,3703,3704]
    for a in range(2):
        for b in range(2):
            terms=new_anchors[a]+new_units[b]+(171,)
            assert antichain(terms+(5931,)) and sum(q[i] for i in terms)==79281359+2*a+b
            assert all(any(q[i]%p==0 for p in (23,29,31,37,53,71,167,1031,1063)) for i in terms)
    return 20150+4*lo, 20153+4*hi


def subset_map(indices):
    sums = {0:0}
    for at,i in enumerate(indices):
        sums.update({s+q[i]//4:m|(1<<at) for s,m in sums.items()})
    return sums


def witness(n,forbid):
    if not set(forbid)<=set(coarse) or len(set(forbid))>2:raise ValueError('at most two coarse indices')
    if not (20150+4*data['lo']<=n<=20153+4*data['hi']): raise ValueError('target outside claimed interval')
    s,r = divmod(n-20150,4)
    selected = list(anchors[r//2]+units[r%2])
    eligible = [i for i in tail if i not in forbid]
    hi = data['seedhi']+sum(q[i]//4 for i in eligible)
    for i in reversed(eligible):
        hi -= q[i]//4
        if s>hi:
            s -= q[i]//4
            selected.append(i)
        assert data['lo']<=s<=hi
    eligible = [i for i in seed if i not in forbid]
    mid = len(eligible)//2
    front,back = eligible[:mid],eligible[mid:]
    first,last = subset_map(front),subset_map(back)
    u = next(v for v in first if s-v in last)
    for terms,mask in ((front,first[u]),(back,last[s-u])):
        selected.extend(i for at,i in enumerate(terms) if mask&(1<<at))
    assert sum(q[i] for i in selected)==n and antichain(selected) and not set(selected)&set(forbid)
    return sorted(selected)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--target',type=int)
    p.add_argument('--forbid',nargs='*',type=int,default=[])
    opt=p.parse_args()
    print('Certified inclusive interval',*verify())
    if opt.target is not None:print('Verified witness indices',witness(opt.target,opt.forbid))
