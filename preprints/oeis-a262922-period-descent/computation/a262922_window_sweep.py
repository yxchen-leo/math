"""Projection sweep for an odd center A/B at two, zero at all odd primes."""
from a262922_local_sweep import *
def children(R,i,y,p,A,B,W):
    # y=W*eta, p parity(X)
    l=gcd(odd(y),odd(i))
    assert i
    m=low(B*i+A)
    if p or m==1:
        if l==1:yield y+W*(R+i),(p+i+R+1)%2,1
        else:yield y//l,p,l
    else:
        q=2
        while q<=m and y%q==0:
            yield y//(l*q),1,l*q
            if q==m:yield y//(l*q),0,l*q
            q*=2
def seeds(R,W,top):
    return {(x+s*(1<<j),p) for x in [0,W*R] for j in range((top*W).bit_length()) for s in [-1,1] for p in range(2)}
def scan(R,A,B,W,top=400,cap=1000,verbose=False,reset=False,limit=10**6):
    S=seeds(R,W,cap)
    cost=0; peak=0; cand=set()
    for i in range(1,top+1):
        if not S or cost>limit:return i,cost,peak,len(S),cand
        cost+=len(S);peak=max(peak,len(S))
        if reset:
            for y,p in S:
                if 0<y<=6*W*i and (A+B*i)*y%(2*W*low(i))==(p*B*i*W)%(2*W*low(i)):
                    cand.add((i,y//gcd(y,W*i)))
        S={(z,q) for y,p in S for z,q,g in children(R,i,y,p,A,B,W)}
        if verbose and (i%10==0 or i<4):print(i+1,len(S),cost,len(cand))
    return top+1,cost,peak,len(S),cand
def left(R,A,B,H,lower=None,cap=0):
    S={(y,p) for y in range(-6*(H+7)+1,cap+1) for p in range(2)};cost=0
    for j in range(H,lower or 0,-1):
        cost+=len(S)
        S={(z,q) for y,p in S for z,q,g in children(R,-j,y,p,A,B,1)}
    return S,cost
if __name__=='__main__':
    for R in range(4,9):
        for W in [1,16,128,1024,2048]:
            i,c,m,n,v=scan(R,1,3,W,top=400,reset=True)
            print(R,W,i,c,m,n,len(v),flush=True)
