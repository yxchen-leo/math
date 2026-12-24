"""All arithmetic progressions in unions of scaled regular diagonal images.
Finite enumeration by coefficient square classes and valuation gaps.
This checker only uses the Python standard library. Assertions must be enabled.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations,product
from math import gcd,prod
from pathlib import Path
import json

# Table I in Jones & Pall (1939), p. 190. A literal list by the
# unordered square-free kernels of the three pairwise products.
GROUPS = (
    ((1,1,1),(1,1,4),(1,1,9),(1,1,16),(1,4,4),(1,4,16),(1,4,36),(1,9,9),(1,16,16)),
    ((1,1,2),(1,1,8),(1,2,2),(1,2,4),(1,2,8),(1,2,16),(1,2,32),(1,4,8),(1,8,8),(1,8,16),(1,8,32),(1,8,64)),
    ((1,1,3),(1,1,12),(1,3,3),(1,3,4),(1,3,9),(1,3,12),(1,3,36),(1,4,12),(1,9,12),
     (1,12,12),(1,12,36),(1,16,48),(1,48,144),(3,3,4),(3,4,4),(3,4,12),(3,4,36),(3,16,48)),
    ((1,1,5),(1,5,5),(1,5,25)),
    ((1,1,6),(1,1,24),(1,4,6),(1,4,24),(1,6,6),(1,6,9),(1,6,16),(1,6,24),(1,9,24),(1,16,24),(1,24,24),
     (2,2,3),(2,3,3),(2,3,8),(2,3,12),(2,3,18),(2,3,48),(3,3,8),(3,8,8),(3,8,12),(3,8,48),(3,8,72)),
    ((1,1,21),(1,9,21),(1,21,21),(3,3,7),(3,7,7),(3,7,63)),
    ((1,2,3),(1,2,6),(1,3,6),(1,3,18),(1,6,18),(1,8,24),(1,24,72),(2,3,6),(2,3,9),(2,6,9),(3,8,24),(8,9,24)),
    ((1,2,5),(1,2,10),(1,5,8),(1,5,10),(1,5,40),(1,8,40),(2,5,10),(5,8,40)),
    ((1,3,10),(1,3,30),(1,10,30),(1,40,120),(2,5,6),(2,5,15),(2,6,15),(3,10,30),(3,40,120),(5,6,15),(5,8,24),(8,15,24))
)
PS=(2,3,5,7)


@lru_cache(None)
def valuation(n,p):
    assert n>0
    i=0
    while n%p==0:
        n//=p
        i+=1
    return i


def kernel(n):
    return prod(p for p in PS if valuation(n,p)%2)


def edge(g):
    a,b,c=g
    return (kernel(a*b),kernel(a*c),kernel(b*c))


def exp(p):
    return 3 if p==2 else 1


def units(p):
    return tuple(x for x in range(1,p**exp(p)) if x%p)


def check_groups(all_forms):
    source=[g for group in all_forms for g in group]
    assert len(set(source))==len(source)
    for g in source:
        assert gcd(*g)==1 and tuple(sorted(g))==g
        for x in g:
            assert prod(p**valuation(x,p)for p in PS)==x
    signatures=set()
    for group in all_forms:
        sig=tuple(sorted(edge(group[0])))
        assert sig not in signatures
        assert all(tuple(sorted(edge(g)))==sig for g in group)
        signatures.add(sig)
    return len(source)


def orders(group):
    ref=edge(group[0])
    candidates={g for triple in group for g in permutations(triple) if edge(g)==ref}
    assert {tuple(sorted(g))for g in candidates}==set(group)
    return tuple(sorted(candidates))


def scales(ordered,p):
    gamma=tuple(tuple(valuation(x,p)for x in g)for g in ordered)
    B=max(map(max,gamma))
    options={}
    for gap in product(range(B+2),repeat=3):
        if min(gap):continue
        compatible=[len({(x+y)%2 for x,y in zip(gap,v)})==1 for v in gamma]
        assert len(set(compatible))==1
        if not compatible[0]:continue
        eta=tuple(min(x+y for x,y in zip(gap,v)) for v in gamma)
        assert all(0<=z<=B for z in eta)
        row=tuple(B-z for z in eta)
        options.setdefault(row,gap)
    assert options
    return B,options


@lru_cache(None)
def residues(p,coeff,level):
    # Normalise all three summands by their minimum order. A unit term
    # lifts the entire resulting class modulo p^epsilon.
    prec=exp(p)
    modulus=p**prec
    squares={u*u % modulus for u in units(p)}
    choices=[]
    for a in coeff:
        r=valuation(a,p)
        unit=a//(p**r)
        terms={0}
        for t in range(prec):
            if level+t>=r and (level+t-r)%2==0:
                terms.update(p**t*unit*v % modulus for v in squares)
        choices.append(terms)
    return {sum(u)%modulus for u in product(*choices) if any(x%p for x in u)}


@lru_cache(None)
def local(coeff,p,cap):
    # Bit (v,u) records p^v * u, up to unit squares. Two last rows
    # represent the entire periodic tail. Zero is available separately.
    eps=exp(p)
    modulus=p**eps
    assert cap>=max(valuation(a,p) for a in coeff)+eps
    rows=[]
    for v in range(cap+2):
        rows.append(tuple(any((p**(v-m)*u)%modulus in residues(p,coeff,m) for m in range(v+1))
                          for u in units(p)))
    return sum(int(b)<<i for i,b in enumerate(x for row in rows for x in row))


def boxes(ordered,primes,bounds,exponents):
    options={}
    for i,g in enumerate(ordered):
        h=prod(p**row[i] for p,row in zip(primes,exponents))
        coeff=tuple(sorted(h*x for x in g))
        key=tuple(local(coeff,p,cap) for p,cap in zip(primes,bounds))
        assert all(key)
        options.setdefault(key,(g,h))
    # Discard boxes contained in another box, including equality once.
    return {k:v for k,v in options.items() if not any(
        k!=r and all((x&y)==x for x,y in zip(k,r)) for r in options)}

@lru_cache(None)
def ball_types(p,cap,words):
    all_indices=(1<<len(words))-1
    U=units(p)
    rows=[]
    for v in range(cap+2):
        row=[]
        for j,u in enumerate(U):
            bit=1<<(v*len(U)+j)
            row.append(sum(1<<i for i,x in enumerate(words) if x&bit))
        rows.append(row)
    family={}
    def add(members,ball):
        # Repeated masks do not change either quantifier.
        signature=tuple(sorted(set(members)))
        if 0 not in signature:
            family.setdefault(signature,ball)
    add([all_indices],['point',0])
    for v in range(cap+2):
        for d in range(1,exp(p)+1):
            for a in sorted({x%(p**d) for x in U}):
                members=[t for t,u in zip(rows[v],U) if (u-a)%(p**d)==0]
                add(members,[v+d,a*p**v])
        if v<=cap:
            add([all_indices]+[t for row in rows[v:] for t in row],[v,0])
    return family


def check_family(box,primes,bounds):
    assert box
    top=(1<<len(box))-1
    choices=[ball_types(p,cap,tuple(k[i] for k in box))
             for i,(p,cap) in enumerate(zip(primes,bounds))]
    tested=0
    nonempty=0
    failures=[]
    for combo in product(*choices):
        tested+=1
        # Intersection for one fixed tuple of local values.
        meets={top}
        for s in combo:
            meets={v&u for v in meets for u in s}
        if 0 in meets:continue
        nonempty+=1
        common=top
        for s in combo:
            for v in s:common &= v
        if not common:
            failures.append(([d[t]for d,t in zip(choices,combo)],combo))
    return tested,nonempty,failures


def classify(groups):
    n=check_groups(groups)
    summaries=[]
    errors=[]
    for collection in groups:
        ordered=orders(collection)
        all_data=tuple(scales(ordered,p)for p in PS)
        caps=[2*B+exp(p) for p,(B,choices) in zip(PS,all_data)]
        counts=Counter()
        combos=hits=0
        for exps in product(*(opts for B,opts in all_data)):
            box=boxes(ordered,PS,caps,exps)
            counts[len(box)]+=1
            tested,nonempty,examples=check_family(box,PS,caps)
            combos+=tested
            hits+=nonempty
            if examples:
                gaps=[opts[z] for (B,opts),z in zip(all_data,exps)]
                errors.append((collection[0],gaps,list(box.values()),examples[0]))
        out=dict(signature=sorted(edge(collection[0])),forms=len(collection),ordered=len(ordered),
                 scale_options=[len(opts) for B,opts in all_data],cases=sum(counts.values()),
                 maximal=dict(sorted(counts.items())),tests=combos,covered=hits)
        print(out,flush=True)
        summaries.append(out)
    result=dict(forms=n,groups=summaries,systems=sum(s['cases']for s in summaries),
                tests=sum(s['tests']for s in summaries),covered=sum(s['covered']for s in summaries),
                failures=len(errors))
    print('Totals',n,result['systems'],result['tests'],result['covered'],len(errors),flush=True)
    if errors:print('First two counterexamples',errors[:2])
    return result,errors


if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    result,errors=classify(GROUPS)
    assert not errors and result['forms']==102
    if args.out:
        args.out.write_bytes((json.dumps(result,indent=2)+'\n').encode('ascii'))
