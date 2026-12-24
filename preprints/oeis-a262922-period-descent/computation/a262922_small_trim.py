"""Exploratory compression of small R routines."""
from a262922_small_proof import *
def inspect(r,cap,w=512,limited=False):
    S={(b*w+sign*(1<<j),((1 if b==0 else r%2) if limited else p)) for b in (0,r) for sign in (-1,1)
       for j in range(w.bit_length()+7) for p in (0,1)}
    if limited:S|={(w,0),(2*w,0),(4*w,0),((r+2)*w,1-r%2),((r+4)*w,1-r%2)}
    V=set()
    count=0
    mlen=0
    for i in range(1,LIMIT+1):
        if not S:break
        if callable(cap):l=cap(i)
        else:l=cap
        S={(y,p) for y,p in S if y*l%w==0}
        mlen=max(mlen,len(S))
        count+=len(S)
        for y,p in S:
            if 0<y<=6*w*i and ((i+1)*y-w*i*p)%(2*w*two(i))==0:
                V.add((i,y//gcd(y,w*i)))
        S=propagate(r,i,S,w)
    return i,count,mlen,len(V),max((follow(r,i,c) for i,c in V),default=0)
def near_past(r):
    def ok(k):
        S={(y,p) for y in range(1-6*(k+7),1) for p in (0,1)}
        for i in range(-k,-1): S=propagate(r,i,S,1)
        return (0,0) not in S and (1-r,1) not in S
    k=next(j for j in range(2,65) if ok(j))
    k0=next(j for j in range(2,65) if all(ok(l) for l in range(j,65)))
    jmax=max(j for j in range(k,162) if 6*odd(j)*two(j-1)>=2**((j-1-k)//4))
    danger=[]
    tested=0
    for j in range(2,jmax+1):
        cmax=6*odd(j)*two(j-1)
        if j<=k or cmax>=2**((j-1-k)//4):
            tested+=cmax;danger.append(j)
    return k,k0,jmax,tested,danger
if __name__=='__main__':
    for r in range(4,9):
        print(r,near_past(r),flush=True)
        for h in [512,64,16,4,1,lambda i:2**i.bit_length()]:
            print(h if isinstance(h,int) else 'even',inspect(r,h,limited=True),flush=True)
