"""Check the small optima by a prime-by-prime union DP (no search pruning).
Also verify all displayed witnesses directly by the original gcd recursion.
"""
from pathlib import Path
from math import gcd,prod,factorial
import sys

def require(b,*args):
    if not b:
        raise ArithmeticError(args)

def dp(L):
    primes=[n for n in range(2,16*L+30) if all(n%i for i in range(2,n))]
    table={0:1}
    for p in primes:
        if p>=L:break
        actions=[]
        for j in range(L):
            mask=sum(1<<k for k in range(j+1) if (j-k)%p==0)
            val=p**mask.bit_count()
            n=factorial(mask.bit_count()-1)
            while n%p==0:
                val*=p
                n//=p
            actions.append((mask,val))
        nxt=dict(table)
        for old,val in table.items():
            for new,f in actions:
                u=old|new
                if u not in nxt or nxt[u]>val*f:
                    nxt[u]=val*f
        table=nxt
    q=[p for p in primes if p>=L]
    rest=[prod(q[:k]) for k in range(L+1)]
    return min(v*rest[L-i.bit_count()] for i,v in table.items())

def main(path,limit):
    rows=Path(path).read_text(encoding='utf8').splitlines()
    require(len(rows)>=limit,len(rows),limit)
    for L,r in enumerate(rows,1):
        k,G,n,m,word,count,who=r.split()
        require(int(k)==L,k,L)
        for N in [int(n),int(n)+int(m),int(n)+1789*int(m)]:
            x=int(G)
            gs=list(map(int,word.split(',')))
            require(len(gs)==L,L)
            for i,g in enumerate(gs):
                require(g>1 and gcd(x,N+i)==g,L,g)
                x//=g
            require(x==1,L,x)
        if L<=limit:
            v=dp(L)
            require(int(G)==v,L,G,v)
            print('optimum',L,v,flush=True)
    print('all direct gcd checks through',len(rows),'unpruned DP through',limit)
if __name__=='__main__':
    main(Path(__file__).with_name('division-min-100.txt'),int(sys.argv[1]) if len(sys.argv)>1 else 17)


