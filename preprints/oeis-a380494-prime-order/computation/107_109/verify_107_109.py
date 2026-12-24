"""Recheck necessary conditions for the occurrence of 109 before 107 in A380494.

Run with Python 3.10+ and NumPy, with bounds.tsv and depth_37_63.json beside this file.
Indices in the mathematical argument start at 1. All counts use integer arithmetic.
The program recomputes the starting table, coverage cuts and the two final exclusions.
"""

from bisect import bisect_left
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd, lcm
from pathlib import Path
import json

import numpy as np



def witnesses(limit, divisor, total, stop=2):
    """Find up to two multiples at most limit with the exact target sum."""
    digits = tuple(map(int, str(limit)))

    @cache
    def suffix(pos, residue, left, tight):
        length = len(digits) - pos
        if left < 0 or left > 9 * length:
            return ()
        if length == 0:
            return (0,) if not residue and not left else ()
        values = []
        hi = digits[pos] if tight else 9
        for digit in range(max(0, left - 9 * (length - 1)), min(hi, left) + 1):
            for tail in suffix(pos + 1, (10 * residue + digit) % divisor,
                               left - digit, tight and digit == hi):
                values.append(digit * 10 ** (length - 1) + tail)
                if len(values) == stop:
                    return tuple(values)
        return tuple(values)

    return suffix(0, 0, total, True)


def read_rows():
    rows = defaultdict(dict)
    for line in (Path(__file__).parent / 'bounds.tsv').read_text().splitlines():
        p, d, limit, secondary, witness = map(int, line.split())
        rows[p][d] = limit, secondary, witness
    return rows


def all_histograms(queries):
    """Exact digit sum counts of positive multiples <= each queried bound."""
    by_mod = defaultdict(set)
    for mod, x in queries:
        assert mod >= 1 and x < 10**16
        by_mod[mod].add(max(0, x))
    answer = {}
    for mod, limits in by_mod.items():
        events = defaultdict(list)
        for x in limits:
            ans = np.zeros(145, dtype=np.int64)
            answer[mod, x] = ans
            ds = 0
            prefix = 0
            digits = str(x + 1)
            for pos, char in enumerate(digits):
                k = len(digits) - 1 - pos
                digit = int(char)
                for c in range(digit):
                    residue = (-(prefix * 10 + c) * pow(10, k, mod)) % mod
                    events[k].append((ans, ds + c, residue))
                prefix = prefix * 10 + digit
                ds += digit
        prev = np.zeros((mod, 1), dtype=np.int64)
        prev[0, 0] = 1
        for k in range(1 + max(events)):
            if k:
                width = prev.shape[1]
                cur = np.zeros((mod, width + 9), dtype=np.int64)
                shift_base = pow(10, k - 1, mod)
                for digit in range(10):
                    shift = (shift_base * digit) % mod
                    dst = cur[:, digit:digit + width]
                    if shift:
                        dst[shift:] += prev[:-shift]
                        dst[:shift] += prev[-shift:]
                    else:
                        dst += prev
                prev = cur
            for arr, offset, residue in events[k]:
                arr[offset:offset + prev.shape[1]] += prev[residue]
        for x in limits:
            arr = answer[mod, x]
            arr[0] = 0
            assert sum(map(int, arr)) == x // mod, (mod, x)
    return answer


def baselines():
    rows = read_rows()
    queries = set()
    for p in [107, 109]:
        for d, (limit, e, v) in rows[p].items():
            queries.add((d, limit))
            queries.add((d, limit - 1))
    hist = all_histograms(queries)
    for p in [107, 109]:
        allowed = set(rows[p])
        assert 2 in allowed
        for d, (limit, e, v) in rows[p].items():
            assert sum(map(int, str(v))) == p - 1 and v > 0
            if not e:
                assert v % d == 0 and v <= limit
            else:
                assert v % e == 0 and hist[d, limit][e - 1] >= v // e + 1
            assert all(s + 1 in allowed or s + 1 == p
                       for s, cnt in enumerate(hist[d, limit - 1]) if cnt)
    return rows


def candidates(rows):
    allowed = sorted(rows[107].keys() & rows[109].keys())
    bounds = {d: min(rows[p][d][0] for p in [107, 109]) - 1 for d in allowed}
    result = {}
    for d in allowed:
        limit = min(rows[107][d][0] - 1, rows[109][d][0] + d - 1)
        v = witnesses(limit, d, 108, stop=1)
        if v and not witnesses(v[0]-1, d, 106, stop=1):
            result[d] = v[0]
    return bounds, result


def source_caps(bounds):
    """Upper bound distinct used labels at each digit sum by disjoint size bands."""
    cutoffs = sorted({0, *bounds.values()})
    bands = []
    queries = set()
    for lo, hi in zip(cutoffs, cutoffs[1:]):
        minimal = []
        for e in sorted(bounds):
            if bounds[e] >= hi and not any(e % b == 0 for b in minimal):
                minimal.append(e)
        if not minimal:
            continue
        # Subtract the overlap with the first class; never subtract twice from one class.
        anchor = minimal[0]
        mods = {1, *minimal, *(lcm(anchor, e) for e in minimal[1:])}
        queries.update((m, x) for m in mods for x in [lo, hi])
        bands.append((lo, hi, minimal))
    hist = all_histograms(queries)
    total = np.zeros(145, dtype=np.int64)
    for lo, hi, minimal in bands:
        def span(m):
            return hist[m, hi] - hist[m, lo]
        anchor = minimal[0]
        count = span(anchor).copy()
        for e in minimal[1:]:
            count += span(e) - span(lcm(anchor, e))
        total += np.minimum(span(1), count)
    total[1] += 1  # initial label 1 need not be produced by a driver
    return {f: int(total[f - 1]) for f in bounds}


SMALL_WHEEL = 2310
BRUN_WHEEL = 27720


@lru_cache(maxsize=108)
def suffix_hist(d):
    prev=np.zeros((d,1),dtype=np.int64)
    prev[0,0]=1
    tables=[prev]
    for k in range(14):
        width=prev.shape[1]
        cur=np.zeros((d,width+9),dtype=np.int64)
        for v in range(10):
            cur[:,v:v+width]+=np.roll(prev,(v*pow(10,k,d))%d,axis=0)
        tables.append(cur)
        prev=cur
    return tables


def histogram(d,x):
    tables=suffix_hist(d)
    result=np.zeros(145,dtype=np.int64)
    value=0
    s=0
    digits=str(x+1)
    for j,c in enumerate(digits):
        k=len(digits)-1-j
        for v in range(int(c)):
            r=(-(value*10+v)*pow(10,k,d))%d
            h=tables[k][r]
            result[s+v:s+v+len(h)]+=h
        value=value*10+int(c)
        s+=int(c)
    result[0]=0
    return result


def count_upper(d, upper, available):
    def fails(k):
        cnt=histogram(d,k*d)
        # At most one forced predecessor lacks its successor in the prefix.
        return np.maximum(cnt-available,0).sum()>1
    hi=upper//d
    if not fails(hi): return upper
    lo=0
    while hi-lo>1:
        m=(hi+lo)//2
        if fails(m): hi=m
        else: lo=m
    return lo*d


def minimal_divisors(numbers):
    chosen = []
    for n in sorted(set(numbers)):
        if not any(n % m == 0 for m in chosen):
            chosen.append(n)
    return tuple(chosen)


@lru_cache(maxsize=None)
def wheel_table(divisors):
    from math import lcm
    period = lcm(1, *divisors)
    assert SMALL_WHEEL % period == 0
    table = [0]
    for n in range(1, period+1):
        table.append(table[-1] + all(n % m for m in divisors))
    return table


@lru_cache(maxsize=None)
def sieve_spec(bad):
    small = tuple(b for b in bad if SMALL_WHEEL % b == 0)
    rest = [b for b in bad if SMALL_WHEEL % b != 0]
    terms = [(1, wheel_table(small))]
    for b in rest:
        reduced = minimal_divisors(d // gcd(b, d) for d in small)
        terms.append((b, wheel_table(reduced)))
    return terms


def sieve_lower(spec, lo, hi):
    # Number in (lo,hi] avoiding all bad divisors, bounded from below.
    total = 0
    for i,(div,table) in enumerate(spec):
        a,b=lo//div,hi//div
        w=len(table)-1
        count=(b//w-a//w)*table[-1]+table[b%w]-table[a%w]
        total += count if i==0 else -count
    return max(0,total)


def boundaries(d, bounds):
    # For n=d*k, k in (lo,hi] and e not dividing d, e can produce n
    # only while k <= floor(bounds[e]/d) and e/gcd(d,e) divides k.
    rest = {e:b//d for e,b in bounds.items() if d%e and b>=d}
    divs = {e:b//d for e,b in bounds.items() if d%e==0}
    cuts = sorted({0, *(b//d for b in bounds.values()), bounds[d]//d})
    bands=[]
    for lo,hi in zip(cuts,cuts[1:]):
        if lo>=bounds[d]//d: break
        bad = minimal_divisors(e//gcd(d,e) for e,b in rest.items() if b>lo)
        bands.append((lo,hi,sieve_spec(bad)))
    return bands,divs


def infer_bound(d, bounds, caps):
    bands,divs = boundaries(d,bounds)
    if not bands:
        return bounds[d]
    # For each cut t, all counted labels above d*t require an eligible
    # divisor of d. The supply for each such producer is bounded by
    # its digit-sum predecessors and by the possible labels in that band.
    cuts=sorted({0,*divs.values()})
    sums=[0]
    positions=[0]
    for lo,hi,spec in bands:
        sums.append(sums[-1]+sieve_lower(spec,lo,hi))
        positions.append(hi)
    def deficit(k):
        j=bisect_left(positions,k)
        if j==0: return False
        lo,hi,spec=bands[j-1]
        last=sieve_lower(spec,lo,k)
        for a in cuts:
            if a>=k: break
            start=bisect_left(positions,a)
            need=sums[j-1]-sums[start]+last
            supply=sum(min(caps[e], max(0,min(k,b)-a)) for e,b in divs.items())
            if need>supply: return True
        return False
    hi=bounds[d]//d
    if not deficit(hi):
        return hi*d
    lo=0
    while hi-lo>1:
        m=(hi+lo)//2
        if deficit(m): hi=m
        else: lo=m
    return (hi-1)*d


def adjust_divisors(bounds):
    return {e:min([b]+[((v//f+1)*f-1)//e*e for f,v in bounds.items() if f%e==0])
            for e,b in bounds.items()}


def get_bands(bounds, d, k):
    tops = {e:min(k,b//d) for e,b in bounds.items()}
    stops = sorted({0,k,*tops.values()})
    return [(lo,hi,tuple(e for e,h in tops.items() if h>=hi))
            for lo,hi in zip(stops,stops[1:])]


@lru_cache(None)
def table(divisors):
    period=lcm(1,*divisors)
    out=bytearray([1])*period
    for e in divisors:
        out[0:period:e]=bytes((period-1)//e+1)
    # Prefix at r counts the positive survivors <=r (r<period).
    a=[0]
    for n in range(1,period):
        a.append(a[-1]+out[n])
    return a,a[-1]+out[0]


@lru_cache(None)
def polys(bad):
    small=tuple(m for m in bad if BRUN_WHEEL%m==0)
    rest=tuple(m for m in bad if BRUN_WHEEL%m)
    co=Counter({1:1})
    for z in (1,2,3):
        for group in combinations(rest,z):
            co[lcm(*group)] += -1 if z%2 else 1
    terms=[]
    for m,v in co.items():
        if not v: continue
        reduced=minimal_divisors(e//gcd(e,m) for e in small)
        if 1 not in reduced:
            terms.append((m,v,table(reduced)))
    return terms


def lower_brun(bad,lo,hi):
    if 1 in bad: return 0
    if not bad: return hi-lo
    direct=sieve_lower(sieve_spec(bad),lo,hi)
    total=0
    for m,v,(a,w) in polys(bad):
        n1,n2=lo//m,hi//m
        t=len(a)
        total+=v*((n2//t-n1//t)*w+a[n2%t]-a[n1%t])
    return max(0,direct,total)


def cut_check(d, k, bounds, caps, side, low=0):
    remaining=set(bounds)-set(side)
    required=0
    for lo,hi,active in get_bands(bounds,d,k):
        if hi<=low: continue
        bad=minimal_divisors(e//gcd(e,d) for e in active if e in remaining)
        required+=lower_brun(bad,max(lo,low),hi)
    supply=0
    for e in side:
        interval=max(0, min(k,bounds[e]//d)//(e//gcd(e,d))-low//(e//gcd(e,d)))
        supply+=min(caps[e],interval)
    return required,supply


@lru_cache(None)
def floor_polynomial(bad):
    wheel=360360
    base={1:1}
    rest=[]
    for m in bad:
        if wheel % m:
            rest.append(m)
            continue
        nxt=Counter(base)
        for k,n in base.items():
            nxt[lcm(k,m)]-=n
        base={k:n for k,n in nxt.items() if n}
    tail=Counter({1:1})
    for r in (1,2,3):
        for subset in combinations(rest,r):
            tail[lcm(*subset)]+=(-1)**r
    full=Counter()
    for a,u in base.items():
        for b,v in tail.items():
            if v: full[lcm(a,b)]+=u*v
    return tuple((m,c) for m,c in full.items() if c)


def floor_cut(d,k,bounds,side):
    switches=sorted({0,k,*(min(k,b//d) for b in bounds.values())})
    need=0
    for lo,hi in zip(switches,switches[1:]):
        candidates=set(e//gcd(d,e) for e,b in bounds.items() if e not in side and b>=hi*d)
        if 1 in candidates: continue
        bad=tuple(sorted(v for v in candidates
                         if not any(v!=u and v%u==0 for u in candidates)))
        poly=floor_polynomial(bad)
        need+=max(0,sum(c*(hi//m-lo//m) for m,c in poly))
    return need


@lru_cache(None)
def ie(divisors):
    coeff={1:1}
    for e in divisors:
        nxt=coeff.copy()
        for m,n in coeff.items():
            v=lcm(e,m)
            nxt[v]=nxt.get(v,0)-n
        coeff={k:n for k,n in nxt.items() if n}
    return coeff


def ordered_lanes(front):
    return sorted((e for e in front if front[e]>=e),key=lambda e: -front[e]//e)


def force_counts(d,counts):
    return {e:e*max(0,int(counts[e-1])-int(e==d)) for e in range(2,109)}


def bands(front):
    stops=sorted({0,*front.values()})
    for lo,hi in zip(stops,stops[1:]):
        divs=[]
        for e in sorted(front):
            if front[e]>=hi and not any(e%f==0 for f in divs):
                divs.append(e)
        if divs: yield lo,hi,divs


def lower_size(front):
    # Use up to 11 progressions per numerical band. Their union is counted exactly.
    total=1
    for lo,hi,divs in bands(front):
        poly=ie(tuple(divs[:11]))
        avoided=sum(n*(hi//m-lo//m) for m,n in poly.items())
        total+=hi-lo-avoided
    return total


def count_from_front(front,count_lanes):
    import numpy as np
    chosen=ordered_lanes(front)[:count_lanes]
    used={e:front[e] for e in chosen}
    b1=list(bands(used))
    mods={(lcm(e,f),x) for lo,hi,es in b1 for e in es for f in es for x in (lo,hi)}
    counts=all_histograms(mods)
    low=np.zeros(145,dtype=np.int64)
    for lo,hi,es in b1:
        def span(e): return counts[e,hi]-counts[e,lo]
        pairs=np.array([[span(lcm(e,f)) for f in es] for e in es])
        singles=pairs[np.arange(len(es)),np.arange(len(es))]
        overlap=np.zeros_like(singles)
        add=np.zeros_like(low)
        for i in range(len(es)):
            new=singles[i]-overlap[i]
            add+=np.maximum(0,new)
            overlap+=pairs[i]*(new>0)
        # All calculations are per digit sum. Accepted sets may differ by coordinate.
        low+=add
    low[1]+=1
    return low


def depth_bound(d,y,stages=2,count_lanes=12):
    h=all_histograms([(d,y-d)])[d,y-d]
    h[1]+=1
    front=force_counts(d,h)
    front[d]=max(front[d],y-d)
    for _ in range(stages-1):
        nxt=force_counts(d,count_from_front(front,count_lanes))
        front={e:max(front[e],nxt[e]) for e in front}
    return lower_size(front)


def replay_bands(lanes,front):
    stops=sorted({0,*front})
    for a,b in zip(stops,stops[1:]):
        active=[]
        for e,top in zip(lanes,front):
            if top>=b and not any(e%f==0 for f in active):
                active.append(e)
        yield a,b,active


def weighted_lower(pair):
    n=pair.shape[0]
    singles=pair[np.arange(n),np.arange(n)]
    rows=pair.sum(axis=1)
    s1=singles.sum(axis=0)
    assert int(s1.max())<2**63//32768
    # Cauchy-Schwarz applied to sum_{x in A_i} 1/multiplicity(x).
    share=32768*singles//np.maximum(rows,1)
    lower=(singles*share).sum(axis=0)//32768
    twice=rows.sum(axis=0)-s1
    for r in range(1,5):
        den=r*(r+1)
        # Integer-valued union size allows rounding this lower estimate up.
        lower=np.maximum(lower,(2*r*s1-twice+den-1)//den)
    overlap=np.zeros_like(singles)
    ordered=np.zeros_like(s1)
    for j in range(n):
        new=singles[j]-overlap[j]
        ordered+=np.maximum(0,new)
        overlap+=pair[j]*(new>0)
    return np.maximum(lower,ordered)


def replay_depth(path):
    data=json.loads(path.read_text())
    lanes=data['divisors']
    assert lanes==sorted(set(lanes)) and all(2<=e<=108 for e in lanes)
    queries=set()
    for chain in data['fronts'].values():
        for front in chain:
            assert len(front)==len(lanes) and all(isinstance(x,int) and 0<=x<=10**12 for x in front)
            for lo,hi,es in replay_bands(lanes,front):
                queries.update((lcm(e,f),x) for e in es for f in es for x in (lo,hi))
    h=all_histograms(queries)
    out={}
    for key,chain in data['fronts'].items():
        d=int(key)
        assert d in (37,63)
        assert chain[0]==[999999999999-d if e==d else 0 for e in lanes]
        for i,front in enumerate(chain):
            counts=np.zeros(145,dtype=np.int64)
            counts[1]=1
            for lo,hi,es in replay_bands(lanes,front):
                pairs=np.array([[h[lcm(e,f),hi]-h[lcm(e,f),lo] for f in es] for e in es])
                counts+=weighted_lower(pairs)
            if i+1<len(chain):
                for e,old,new in zip(lanes,front,chain[i+1]):
                    bound=max(old,e*max(0,int(counts[e-1])-(e==d)))
                    assert new<=bound,(d,i,e,new,bound)
        out[d]=sum(map(int,counts))
    return out



def tighten(bounds, ys, rounds, trace=False):
    for it in range(rounds):
        supply = source_caps(bounds)
        nxt = adjust_divisors({e:infer_bound(e,bounds,supply) for e in bounds})
        capacity = np.zeros(145, dtype=np.int64)
        for e,v in nxt.items():
            capacity[e-1] = min(supply[e], v//e)
        bounds = adjust_divisors({e:count_upper(e,v,capacity) for e,v in nxt.items()})
        if trace:
            print("round",it+1,[e for e,y in ys.items() if bounds[e]>=y-e],flush=True)
    return bounds


def verify():
    raw, ys = candidates(baselines())
    initial = {e:(v//e)*e for e,v in raw.items()}
    print("initial candidates", list(ys), flush=True)
    assert len(ys) == 27
    bounds=tighten(initial,ys,18,trace=True)
    def survivors():
        return [e for e,y in ys.items() if bounds[e]>=y-e]
    supply = source_caps(bounds)
    for e,side in ((33,(33,99)),(37,(37,))):
        need,limit = cut_check(e,ys[e]//e-1,bounds,supply,side)
        print("forced outputs / available predecessors",e,need,limit,flush=True)
    k37=ys[37]//37-1
    certain=min(cut_check(37,k37,bounds,supply,(37,))[0],floor_cut(37,k37,bounds,(37,)))
    small=sum((-1)**j*comb(12,j)*comb(47-10*j,11) for j in range(4))
    assert small==histogram(1,ys[37])[36] and certain-small==785_360_983
    print("digit-sum-36 predecessors strictly above twelve nines",certain-small,flush=True)
    # A tighter cap on 33 removes 99 even if every other cap and supply is frozen.
    k33 = 825_000_000_000//33
    need,limit = cut_check(33,k33,bounds,supply,(33,99))
    print("33 threshold",33*k33,need,limit,flush=True)
    assert min(need,floor_cut(33,k33,bounds,(33,99)))>limit
    bounds[33] = 33*(k33-1)
    k99 = ys[99]//99-1
    need,limit = cut_check(99,k99,bounds,supply,(99,))
    print("99 threshold",99*k99,need,limit,flush=True)
    assert min(need,floor_cut(99,k99,bounds,(99,)))>limit
    bounds[99] = (k99-1)*99
    assert survivors() == [37,39,42,48,51,54,57,63,66,69,102]
    print("remaining necessary cases",[(d,ys[d]) for d in survivors()],flush=True)
    h = histogram(37,ys[37]-37)
    assert sum(map(int,h))==ys[37]//37-1 and h[54]==1_071_704_260
    print("smaller multiples of 37 and those of digit sum 54",sum(map(int,h)),h[54])
    sizes={e:depth_bound(e,ys[e]) for e in survivors()}
    assert min(sizes.values())==35_672_189_769
    print("two-generation lower bounds on terms strictly before y",sizes,flush=True)
    stronger=replay_depth(Path(__file__).with_name('depth_37_63.json'))
    assert stronger=={37:54_061_324_220,63:42_985_448_411}
    sizes.update(stronger)
    assert min(sizes.values())==42_985_448_411
    print("longer successor chains for 37 and 63",stronger,flush=True)
    print("earliest possible index of 109 under the inversion hypothesis",min(sizes.values())+2,flush=True)
    ceiling=1_200_000_000_000
    limited={e:min(v//e,ceiling//e)*e for e,v in initial.items()}
    limited=tighten(limited,ys,10)
    allowed=source_caps(limited)
    need,limit=cut_check(37,k37,limited,allowed,(37,74))
    assert min(need,floor_cut(37,k37,limited,(37,74)))>limit
    print("37 with every earlier output at most",ceiling,need,limit,flush=True)


if __name__=="__main__":
    verify()
