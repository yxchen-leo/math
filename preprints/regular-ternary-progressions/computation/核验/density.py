"""Exact local densities and the sharp gap below one for the full catalogue."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod
from functools import lru_cache
from pathlib import Path
import argparse
import json

from progressions import GROUPS, PS, check_groups, orders, scales, boxes, exp, units


def meet_mass(law,subset):
    return sum((x for a,x in enumerate(law) if (subset&a)==subset),Q(0))


@lru_cache(None)
def laws(p,cap,words):
    eps=exp(p)
    W=units(p)
    row=[]
    for v in range(cap+2):
        row.append([sum(1<<i for i,x in enumerate(words) if x>>((v*len(W))+t)&1)for t in range(len(W))])
    all_laws={}
    def put(weights,ball):
        assert sum(weights)==1
        key=tuple(weights)
        if key not in all_laws or ball[1]<all_laws[key][1]:
            all_laws[key]=ball
    for v in range(cap+2):
        for d in range(1,eps+1):
            for a in sorted(set(x%p**d for x in W)):
                mass=[Q(0)]*(1<<len(words))
                for u,i in zip(W,row[v]):
                    if u%p**d==a:
                        mass[i]+=Q(1,p**(eps-d))
                put(mass,(p**v*a,p**(v+d)))
        mass=[Q(0)]*(1<<len(words))
        for k in range(v,max(v,cap)+2):
            w=Q(1,p**(eps+k-v))
            if k>=cap:
                w/=1-Q(1,p**2)
            j=k if k<=cap else cap+(k-cap)%2
            for i in row[j]:mass[i]+=w
        put(mass,(0,p**v))
    return all_laws


def crt(pairs):
    m=prod(d for _,d in pairs)
    a=sum(t*pow(m//d,-1,d)*(m//d) for t,d in pairs)%m
    assert all(a%d==t for t,d in pairs)
    return a,m


@lru_cache(None)
def combine(masks):
    top=len(masks[0])-1
    values=[prod(meet_mass(d,s) for d in masks) for s in range(1,top+1)]
    prob=sum((-1)**((t+1).bit_count()+1)*x for t,x in enumerate(values))
    assert 0<=prob<=1
    if prob==1:
        assert any(values[(1<<i)-1]==1 for i in range(top.bit_length()))
    return prob


def study():
    assert check_groups(GROUPS)==102
    outcomes=Counter()
    best={}
    signatures=[]
    shape=Counter()
    spectrum=set()
    for group in GROUPS:
        v=orders(group)
        ad=tuple(scales(v,p)for p in PS)
        caps=[2*B+exp(p) for p,(B,_) in zip(PS,ad)]
        mx=Q(0)
        wins=0
        for exps in product(*(o for _,o in ad)):
            box=boxes(v,PS,caps,exps)
            law=[laws(p,cap,tuple(k[i] for k in box))for i,(p,cap)in enumerate(zip(PS,caps))]
            # Inspect every possible point of a product of local images,
            # treating the all-zero tuple of each component separately.
            top=(1<<len(box))-1
            leaves={top}
            for local in law:
                here={j for d in local for j,mass in enumerate(d) if mass}
                leaves={a&b for a in leaves for b in here}
            choices=[y for y in range(1,top+1) if all(y&x for x in leaves if x)]
            least=min(x.bit_count()for x in choices)
            assert least==min(len(box),2)
            shape[len(box),least]+=1
            for tup in product(*law):
                prob=combine(tup)
                outcomes[prob]+=1
                div=prod(p for p,d,t in zip(PS,law,tup)if d[t][1]>1)
                spectrum.add((prob,div))
                if prob==1 or prob==0:continue
                mx=max(mx,prob)
                wins+=1
                if prob not in best:
                    balls=[d[key] for d,key in zip(law,tup)]
                    gaps=[o[x]for x,(_,o)in zip(exps,ad)]
                    m=[max(B,max(t))for t,(B,o)in zip(gaps,ad)]
                    f=[prod(p**(j-t[i])for t,p,j in zip(gaps,PS,m))for i in range(3)]
                    c=prod(p**(j-B)for p,j,(B,_)in zip(PS,m,ad))
                    a,d=crt(balls)
                    best[prob]=dict(f=f,hg=[(h*c,g)for g,h in box.values()],balls=balls,
                                    progression=(a*c,d*c),common=c,
                                    law=[[str(z) for z in item]for item in tup])
        signatures.append((group[0],str(mx),wins))
        print(group[0],mx,wins,flush=True)
    print('maxima',[(str(j),outcomes[j]) for j in sorted(outcomes,reverse=True)[:12]],'types',dict(shape))
    proper=max(j for j in outcomes if j<1)
    print('best',proper,best[proper],flush=True)
    minimal=sorted((s,d) for s,d in spectrum if not any((s,b) in spectrum and b!=d and d%b==0 for b in range(1,d)))
    print('minimal pairs',len(minimal))
    return dict(classes=len(outcomes),tests=sum(outcomes.values()),maximum_below_one=str(proper),
                spectrum=[[str(s),d]for s,d in minimal],
                uniform=outcomes[Q(1)],by_group=signatures,
                components=[(n,m,v)for (n,m),v in sorted(shape.items())],
                example=best[proper],distribution={str(x):outcomes[x]for x in sorted(outcomes)})


if __name__=='__main__':
    if not __debug__:raise ValueError('Assertions required')
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path)
    ns=parser.parse_args()
    data=study()
    if ns.out:
        ns.out.write_bytes((json.dumps(data,indent=2)+'\n').encode('ascii'))
