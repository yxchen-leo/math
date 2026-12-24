"""Independently certify the global minimum by a relaxed covering knapsack.
Assign p in increasing order; no assumptions on private right endpoints.
All arithmetic is exact."""
from math import isqrt,factorial,prod
from pathlib import Path
import sys

def require(b,*args):
    if not b:raise ArithmeticError(args)

def certify(L,limit):
    primes=[p for p in range(2,16*L+30) if all(p%d for d in range(2,isqrt(p)+1))]
    small=[p for p in primes if p<L]
    large=[p for p in primes if p>=L]
    require(len(large)>=L)
    finish=[prod(large[:k]) for k in range(L+1)]
    options=[]
    for p in small:
        choices=[(0,1)]
        for a in range(p):
            mask=0
            for j in range(a,L,p):
                mask+=1<<j
                f=factorial(j//p)
                cost=p**mask.bit_count()
                while f%p==0:
                    cost*=p;f//=p
                choices.append((mask,cost))
        options.append(choices)
    calls=[0]*(len(small)+1)
    def defeat(i,mask,spent):
        left=mask.bit_count()
        if spent*finish[left]<limit:
            raise ArithmeticError('found smaller',L,i,spent,mask)
        calls[i]+=1
        if not left or i==len(small):return
        # Per prime, minimum total cost for each possible cardinality.
        # We may cap at left since a real cover assigns each slot just once.
        actions=[]
        for j in range(i,len(small)):
            val={0:1}
            for t,cost in options[j][1:]:
                k=(t&mask).bit_count()
                if k and (k not in val or cost<val[k]):
                    val[k]=cost
            actions.append(val)
        # Relaxed min-product knapsack; allow any overlap of new slots, keeping
        # the real cost of a prime option even when some slots were duplicates.
        costs=finish[:left+1]
        for row in reversed(actions[1:]):
            costs=[min(c*costs[max(0,a-k)] for k,c in row.items()) for a in range(left+1)]
        i0=options[i]
        seen=set()
        for t,cost in i0:
            rest=mask&~t
            if spent*cost*costs[rest.bit_count()]>=limit:
                continue
            if rest in seen:continue
            seen.add(rest)
            defeat(i+1,rest,spent*cost)
    for z in options:z.sort(key=lambda t:t[1])
    defeat(0,(1<<L)-1,1)
    return calls

if __name__=='__main__':
    lo,hi=(int(sys.argv[1]),int(sys.argv[2])) if len(sys.argv)>2 else (1,100)
    data=Path(__file__).with_name('division-min-100.txt').read_text().splitlines()
    require(len(data)>=hi)
    for L in range(lo,hi+1):
        r=data[L-1].split()
        require(int(r[0])==L)
        calls=certify(L,int(r[1]))
        print(L,r[1],sum(calls),*calls,flush=True)


