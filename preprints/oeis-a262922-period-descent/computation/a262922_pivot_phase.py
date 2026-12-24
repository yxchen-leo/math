"""Shift the 2-adic centre of a window at -R. Nonzero projected inputs."""
from a262922_phase import v2
from math import gcd
def next_neg(R,b,j,y,u):
    # clock K-R+j; K=-h at 2, b=-h-R
    n=v2(b+j)
    g=gcd(R-j,y)
    if g:g>>=v2(g)
    else:g=3  # symbolic centre and zero, require a nontrivial odd division
    if n==0 or u:
        if g==1:yield y+j,(u+b+j+R)%2
        else:yield y//g,u
    if n>0 and not u:
        for h in range(1,min(n,v2(y))+1):
            for p in ((0,1) if h==n else (1,)):
                yield y//(g<<h),p
def run(R,b,L,t=0):
    S={(-x,p) for x in range(1,42+6*t) for p in [0,1]}
    count=len(S)
    zero=False
    for j in range(-t,L):
        if not S:return j,count,zero
        S={w for y,p in S for w in next_neg(R,b,j,y,p)}
        zero=zero or any(y==0 for y,p in S)
        count+=len(S)
    return L,count,zero
if __name__=='__main__':
    from sys import argv
    low,high,L,J,t=map(int,argv[1:6])
    bad=[]
    for R in range(low,high+1,2):
        z=min(run(R,b,min(R,L),t)+(b,) for b in range(1,J,2))
        if z[0]>=min(R,L):bad.append(R)
        if R<low+22 or R%100==0:print(R,z,len(bad),bad[-4:],flush=True)
    print('bad',len(bad),bad[:20])
