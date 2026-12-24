"""Exact finite minimization for L consecutive gcd divisions.

A prime with last use j (0-based from the left) must be used at all
earlier positions j-p,j-2p,...; its least possible total cost is
p^(1+floor(j/p)+v_p(floor(j/p)!)). Each prime is used for at most
one such prefix. CRT simultaneously realizes all choices.
No external solver is needed.
"""
from math import gcd,prod,isqrt
import sys

def primes_through(t):
    return [p for p in range(2,t+1) if all(p%k for k in range(2,isqrt(p)+1))]

def require(b,*args):
    if not b:
        raise ArithmeticError(args)

def exponent(j,p):
    n=j//p
    result=n+1
    while n:
        n//=p
        result+=n
    return result

def make_table(L):
    P=primes_through(16*(L+5))
    require(len(P)>L)
    P=P[:L]
    rows=[]
    for j in range(L):
        rows.append([(p,1<<i,sum(1<<k for k in range(j,-1,-p)),
            p**exponent(j,p)) for i,p in enumerate(P)])
    return P,rows

def crt(schedule,L):
    x,mod=0,1
    for j,p in schedule:
        q=p
        while q<=L:
            q*=p
        z=((-j-x)*pow(mod,-1,q))%q
        x+=mod*z
        mod*=q
    return x+mod,mod

def audit(L,G,schedule):
    require(len({p for _,p in schedule})==len(schedule),'repeated prime',schedule)
    require(prod(p**exponent(j,p) for j,p in schedule)==G,'cost',L)
    n,M=crt(schedule,L)
    X=G
    gg=[]
    for j in range(L):
        g=gcd(X,n+j)
        require(g>1,L,j,X,n)
        X//=g
        gg.append(g)
    require(X==1,'residual',L,X)
    return n,M,gg

def solve(L):
    P,rows=make_table(L)
    calls=0
    # First produce cheap valid covers using a cutoff for the small primes.
    val=prod(P)
    path=[(L-1-i,p) for i,p in enumerate(reversed(P))]
    for cut in range(min(12,L)+1):
        for shift in range(L):
            mask=(1<<L)-1
            bits=0
            V=1
            y=[]
            for i in range(cut):
                p=P[i]
                v=[j for j in range(shift%p,L,p) if mask>>j&1]
                if not v:continue
                j=v[-1]
                _,pt,sub,f=rows[j][i]
                bits|=pt;mask&=~sub;V*=f;y.append((j,p))
            while mask:
                j=mask.bit_length()-1
                q=[t for t in rows[j] if not(t[1]&bits)]
                step=next((t for t in q if t[0]>j),q[0])
                p,pt,sub,f=step
                bits|=pt;mask&=~sub;V*=f;y.append((j,p))
            if V<val:
                val=V;path=y
    require(val<prod(P) or L<=1 or all(P[i]>i for i in range(L)))
    def estimate(mask,used,spent):
        if not mask:return spent
        remain=mask.bit_count()
        j=mask.bit_length()-1
        for i,p in enumerate(P):
            if (used>>i)&1:continue
            if p>j:
                spent*=p;remain-=1
            else:
                # At best, one unused prime can cover the densest residue
                # class, paying at least p for each newly covered position.
                best=max((mask & rows[u][i][2]).bit_count() for u in range(j-p+1,j+1))
                if best:
                    best=min(best,remain)
                    spent*=p**best;remain-=best
            if remain<=0 or spent>=val:return spent
        return val
    def walk(mask,used,spent,path0):
        nonlocal calls,val,path
        calls+=1
        if mask==0:
            if spent<val:
                val=spent;path=path0[:]
            return
        j=mask.bit_length()-1
        options=[]
        for p,pt,sub,f in rows[j]:
            if used&pt:continue
            y=spent*f
            if y<val:
                rest=mask&~sub
                est=estimate(rest,used|pt,y)
                if est<val:
                    options.append((est,p,pt,rest,y))
            if p>j:break
        for est,p,pt,rest,y in sorted(options):
            if est>=val:break
            path0.append((j,p))
            walk(rest,used|pt,y,path0)
            path0.pop()
    walk((1<<L)-1,0,1,[])
    n,M,gg=audit(L,val,path)
    return val,n,M,gg,calls,path

if __name__=='__main__':
    a,b=map(int,sys.argv[1:3]) if len(sys.argv)>1 else (1,36)
    for L in range(a,b+1):
        val,n,M,gg,calls,path=solve(L)
        print(L,val,n,M,','.join(map(str,gg)),calls,
              ','.join(f'{j}:{p}' for j,p in sorted(path)),flush=True)


