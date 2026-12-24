"""Complete finite checks for the K=1 at 2, K=0 away from 2 argument.
Uses only Python integers. See A262922小参数的双向排除.md for the proof.
Running with -O is safe, since no check relies on an assert statement.
"""
from math import gcd, isqrt

W = 512
LIMIT = 256

def need(claim, *args):
    if not claim:
        raise ArithmeticError(args)

def two(t):
    need(t != 0, 'two',t)
    return t & -t

def odd(t):
    return abs(t)//two(t) if t else 0

def prime_table():
    """Produce disjoint intervals with sufficiently many separated primes."""
    U = 2**20 - 1
    primes = bytearray([1])*(U+1)
    primes[0]=primes[1]=0
    for p in range(2,isqrt(U)+1):
        if primes[p]:
            primes[p*p::p]=bytes(1+(U-p*p)//p)
    table=[]
    L=1015
    while L<=U:
        ps=[]
        for p in range(L,256,-1):
            if primes[p] and (not ps or p+11<=ps[-1]):
                ps.append(p)
                if len(ps)==(4*L).bit_length():
                    break
        H=min(U,(23*ps[-1]-36)//14)
        need(H>=L and 2*H<2**(len(ps)+1),L,H)
        need(min(ps)-8>=500 and max(ps)<=L,L,ps)
        need(all(a>=b+11 for a,b in zip(ps,ps[1:])),L,ps)
        for p in ps:
            need(14*H+36<=23*p and p>=11 and
                 all(p%d for d in range(2,isqrt(p)+1)),L,p)
        table.append((L,H,ps[::-1]))
        L=H+1
    return table

def step(r,i,a,y,d):
    """X=(K*a+y)/d, slope=a/d in lowest terms. i != 0."""
    need(i and d>0 and a>=0,i,a,y,d)
    if i*a==y:
        need(a>0,i,a,y,d)
        return 0,a,1,True
    # At odd primes eta=y/d has no denominator. At two K equals 1.
    need(y%odd(d)==0 and (a+y)%two(d)==0,i,a,y,d)
    m=gcd(odd(i),y//odd(d))
    u=(a+y)//two(d)
    q=two(u) if i==-1 else gcd(two(i+1),u)
    g=q*m
    if g==1:
        return a+d,y+(r+i)*d,d,False
    h=gcd(a,g)
    need(y%h==0,i,a,y,d,g)
    return a//h,y//h,d*(g//h),False

def follow(r,i,c):
    """Starting immediately after a known reset, reach a forbidden column."""
    a,y,d=0,c,1
    for j in range(i+1,LIMIT+1):
        if d%1024==0 and y<=512*a:
            return j
        a,y,d,_=step(r,j,a,y,d)
    raise ArithmeticError(('post-reset path still live',r,i,c,a,y,d))

def propagate(r,i,S,w):
    """All ordinary successors for (w*eta, parity of X), i != -1,0."""
    m=odd(i)
    v=two(i+1)
    out=set()
    for y,p in S:
        g=gcd(y,m)
        if v==1 or p:
            if g==1:
                out.add((y+w*(r+i),(p+i+1+r)%2))
            else:
                out.add((y//g,p))
        else:
            t=2
            while t<=v and y%t==0:
                z=y//(t*g)
                out.add((z,1))
                if t==v:
                    out.add((z,0))
                t*=2
    return out

def past(r):
    # If the reset just before 0 is at -a, a>160, the virtual input
    # at -64 belongs to [-425,0]. A reset at -1 precludes a reset at 0.
    S={(y,p) for y in range(-425,1) for p in (0,1)}
    for i in range(-64,-1):
        S=propagate(r,i,S,1)
    need((0,0) not in S and (1-r,1) not in S,'past',r,S)
    # Last preceding reset in [-160,-2]. Do not merge distinct slopes.
    starts=hits=0
    vals=set()
    for j in range(2,161):
        for c in range(1,6*odd(j)*two(j-1)+1):
            starts+=1
            a,y,d=0,c,1
            for i in range(1-j,0):
                a,y,d,reset=step(r,i,a,y,d)
                if reset or d%2==0:
                    break
            else:
                if y==0:
                    need(a>0,r,j,c)
                    vals.add(a)
                    hits+=1
    return starts,hits,sorted(vals)

def future(r):
    # Ordinary start at offset 0. For an exceptional reset at -1
    # the ordinary outputs 1 and R+1 are included in this set too.
    S={(b*W+sign*(1<<j),p) for b in (0,r) for sign in (-1,1)
       for j in range(30) for p in (0,1)}
    V=set()
    rows=0
    for i in range(1,LIMIT+1):
        if not S:
            return i,rows,V
        rows+=len(S)
        for y,p in S:
            if (0<y<=6*W*i and ((i+1)*y-W*i*p)%(2*W*two(i))==0):
                V.add((i,y//gcd(y,W*i)))
        S=propagate(r,i,S,W)
    need(not S,'ordinary path still live',r,len(S))
    return LIMIT+1,rows,V

def run(r):
    n,h,vals=past(r)
    first_empty,rows,V=future(r)
    pre=[follow(r,0,c) for c in vals]
    furthest=max(follow(r,i,c) for i,c in V)
    return (r,n,h,vals,pre,first_empty,rows,len(V),furthest)

if __name__=='__main__':
    import sys
    primes=prime_table()
    print('Prime intervals checked:',len(primes),primes[0][0],primes[-1][1],flush=True)
    if '--primes' in sys.argv:
        for lo,hi,P in primes:
            print(lo,hi,','.join(map(str,P)))
    print('R, starts, hits, constants, end from center, empty, states, resets, end after reset')
    for r in range(4,9):
        print(run(r),flush=True)
    print('All checks passed.')
