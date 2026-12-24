"""Small exact calculations for the four-leg group tensors. Python >=3.9."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from math import factorial
import json

def elements(dims):
    return list(product(*(range(d) for d in dims)))

def addition(dims):
    el = elements(dims)
    pos = {a:i for i,a in enumerate(el)}
    return [[pos[tuple((x+y)%d for x,y,d in zip(a,b,dims))]
             for b in el] for a in el]

def signed_sum(dims):
    # Assign a to distinct b, track distinct a+b, including sign inversions.
    table = addition(dims)
    n = len(table)
    state = {(0,0):1}
    for row in table:
        nxt = defaultdict(int)
        for (B,C),val in state.items():
            if not val:
                continue
            unused = (1<<n)-1-B
            while unused:
                rb = unused & -unused
                unused -= rb
                b = rb.bit_length()-1
                rc = 1 << row[b]
                if C & rc: continue
                sign = -1 if (B>>b).bit_count()%2 else 1
                nxt[B|rb,C|rc] += sign*val
        state = {k:v for k,v in nxt.items() if v}
    return state.get(((1<<n)-1, (1<<n)-1),0)

def fourier_sum(dims):
    """Independently extract x_1 ... x_n by inclusion-exclusion over Z[i]."""
    assert all(4 % d == 0 for d in dims)
    el = elements(dims)
    n = len(el)
    elem = [(1,0),(0,1),(-1,0),(0,-1)]
    chars = [[elem[sum(x*y*(4//d) for x,y,d in zip(a,b,dims))%4] for a in el] for b in el]
    inv = [el.index(tuple(-x%d for x,d in zip(a,dims))) for a in el]
    sign = (-1)**((n-sum(i==j for i,j in enumerate(inv)))//2)
    z = 0
    for mask in range(1,1<<n):
        a,b = 1,0
        for chi in chars:
            x=y=0
            bits=mask
            while bits:
                bit=bits&-bits
                bits-=bit
                u,v=chi[bit.bit_length()-1]
                x+=u
                y+=v
            a,b=a*x-b*y,a*y+b*x
            if a==b==0: break
        assert b==0
        z+=(-1)**(n-mask.bit_count())*a
    return sign*z

def ranks(dims):
    # Ranks of 0/1 matrices over Q, via disjoint supports of distinct rows.
    table=addition(dims)
    n=len(table)
    result=[]
    for mask in range(1,8):
        rows=defaultdict(set)
        for a,row in enumerate(table):
            for b,c in enumerate(row):
                x=(a,b,c,c)
                rows[tuple(x[j] for j in range(4) if mask>>j&1)].add(tuple(x[j] for j in range(4) if not mask>>j&1))
        ds={frozenset(r) for r in rows.values()}
        assert sum(map(len,ds))==len(set().union(*ds))
        assert len(ds)==(n*n if mask in (5,6) else n)
        result.append(len(ds))
    return result

def run():
    data=[]
    for dims in [(4,),(2,2),(8,),(4,2),(2,2,2),(4,4),(2,2,2,2),(9,),(3,3)]:
        rs=ranks(dims)
        n=rs[0]
        j=fourier_sum(dims) if n>9 else signed_sum(dims)
        if n<=9 and all(4%d==0 for d in dims):
            assert fourier_sum(dims)==j
        if n>2 and len(dims)==1 and n%2==0:
            assert j==0
        else:
            p=2 if n%2==0 else 3
            def val(a):
                assert a
                k=0
                while a%p==0:
                    k+=1
                    a//=p
                return k
            assert val(j)==val(factorial(n))
        p=2 if n%2==0 else 3
        el=elements(dims)
        profile=[len({tuple((p**i*x)%d for x,d in zip(a,dims)) for a in el}) for i in range(5)]
        data.append(dict(dims=dims,cut_ranks_masks_1_to_7=rs,J=j,I=j*factorial(n),p=p,frobenius_ranks=profile))
        print(dims,j,profile)
    f=Path(__file__).with_name('group_cut_data.json')
    f.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')

if __name__=='__main__':
    run()
