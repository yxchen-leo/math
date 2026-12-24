"""Exact finite part of the two-adic sweep at K = 1 (2), 0 (odd).
Exploration revision. See the note for analytic prerequisites.
"""
from a262922_window_sweep import *
def safe(R,i,c,top=256):
    a,y,d=0,c,1
    for j in range(i+1,top+1):
        if j>=1 and low(d)>512 and y<=512*a:
            return j
        a,y,d,g=transition(R,1,1,j,a,y,d)
    return None
def neg(R,H=64):
    S={(y,p) for y in range(-6*(H+7)+1,1) for p in range(2)}
    for j in range(H,1,-1):
        S={(z,q) for y,p in S for z,q,g in children(R,-j,y,p,1,1,1)}
    return {(y,p) for y,p in S if (y==0 and p==0) or (y==1-R and p==1)}
def prior(R,H=160):
    out=set();count=0; hit=0; ls=[]
    for j in range(2,H+1):
        for c in range(1,6*horizon(-j,1,1)+1):
            a,y,d=0,c,1
            for i in range(1-j,0):
                if i==-1:
                    if y==-a:break
                    if y==0:
                        if a>0 and a%2==0:
                            out.add(odd(a));ls.append((j,c,odd(a)))
                        break
                    if y!=-(R-1)*d or (a+y)%2==0:break
                    out.add(a+d);ls.append((j,c,a+d))
                    break
                a,y,d,g=transition(R,1,1,i,a,y,d)
                if not g or not d%2:break
                if y>0 and i>=-R-1:break
            count+=1
    return count,len(ls),out
def main(R):
    print('Parameter',R,'negative leftover:',neg(R),flush=True)
    n,h,s=prior(R)
    print('prior',n,h,len(s),max(s,default=0),[(c,safe(R,0,c)) for c in s],flush=True)
    i,c,m,n,v=scan(R,1,1,512,top=256,cap=2**20,reset=True,limit=10**7)
    print('ordinary window',i,c,m,n,len(v),flush=True)
    failed=[]; furthest=0
    for j,u in v:
        t=safe(R,j,u)
        if t is None:failed.append((j,u))
        else:furthest=max(furthest,t)
    print('follow',len(failed),failed[:5],furthest,flush=True)
if __name__=='__main__':
    for R in range(4,9):main(R)
