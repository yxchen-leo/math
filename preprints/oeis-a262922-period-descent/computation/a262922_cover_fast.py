"""Minimize the exact product using one branch per last use of each small prime.
For any subsequent prime bound the number of unfilled positions it can
cover at each cost, ignoring conflicts between distinct prime choices.
This gives an exact-integer lower bound for branch and bound.
"""
from a262922_division_min import audit,primes_through,exponent,require
from math import prod
import sys

def solve(n,period=False):
    P=primes_through(16*n+30)
    small=[p for p in P if p<n+int(period)]
    large=[p for p in P if p>=n+int(period)]
    require(len(large)>=n)
    finish=[prod(large[:k])**(1+int(period)) for k in range(n+1)]
    allbits=(1<<n)-1
    options=[]
    for p in small:
        row=[(-1,0,1)]
        for j in range(n):
            cost=p**exponent(j,p)
            if period:
                if n-j==p:
                    cost//=p
                elif (n-j)%p:
                    power=1
                    while power*p<=j:power*=p
                    cost*=power
            row.append((j,sum(1<<k for k in range(j,-1,-p)),cost))
        row.sort(key=lambda t:t[2])
        options.append(row)
    best=finish[n]
    schedule=[(j,p) for j,p in zip(range(n),large)]
    calls=0
    def visit(i,mask,c,path):
        nonlocal best,schedule,calls
        left=mask.bit_count()
        calls+=1
        if c*finish[left]<best:
            best=c*finish[left]
            schedule=path+list(zip((j for j in range(n) if mask>>j&1),large))
        if not left or i==len(small):return
        lb=finish[:left+1]
        for t in range(len(small)-1,i,-1):
            p=small[t]
            # Costs are sorted. Only strict improvements
            # to the capacity matter, even among incomparable subsets.
            cap=0
            orig=lb
            for j,bits,cost in options[t][1:]:
                hits=(bits&mask).bit_count()
                if hits<=cap:continue
                if cap==0:lb=orig[:]
                cap=hits
                for k in range(hits,left+1):
                    z=cost*orig[k-hits]
                    if z<lb[k]:lb[k]=z
                for k in range(hits-1,0,-1):
                    if lb[k]<=cost:break
                    lb[k]=cost
        seen=set()
        choices=[]
        for j,bits,cost in options[i]:
            rem=mask&~bits
            if rem in seen:continue
            seen.add(rem)
            value=c*cost
            lower=value*lb[rem.bit_count()]
            if lower<best:choices.append((lower,j,rem,value))
        for lower,j,rem,value in sorted(choices):
            if lower>=best:break
            visit(i+1,rem,value,path+[(j,small[i])] if j>=0 else path)
    visit(0,allbits,1,[])
    if period:
        return best*prod(small),calls,schedule
    clock,modulus,divs=audit(n,best,schedule)
    return best,clock,modulus,divs,calls,schedule

if __name__=='__main__':
    a,b=map(int,sys.argv[1:3]) if len(sys.argv)>1 else (1,60)
    for L in range(a,b+1):
        val,n,M,gg,calls,path=solve(L)
        print(L,val,n,M,','.join(map(str,gg)),calls,
              ','.join(f'{j}:{p}' for j,p in sorted(path)),flush=True)

