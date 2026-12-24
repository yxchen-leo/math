"""Explore exact odd factors and all admissible 2-adic branches across -R.
This code is for discovery only. A surviving path does not give a witness.
At j=0 the projected integer is negative, so the possible nonzero inputs are
bounded by the ordinary slope estimate. i=j-R and physical clock K+i.
"""
from math import gcd
def oddpart(g):
    return g//(g&-g)
def succ(y,p,j,d,m):
    # d is 2-adic order, m exact or chosen odd part of gcd
    if p or d==0:
        if m==1: yield (y+j,(p+j+1)%2)
        else: yield (y//m,p)
    else:
        for k in range(1,d+1):
            if y%(1<<k):break
            yield y//(m<<k),1
            if k==d:yield y//(m<<k),0
def passcol(states,j,t,r,*,k=12,exit_j=None,unbounded=False,limit=0):
    # t = R+h (mod 2^k). T may be thickened as needed. For j=t mod 2^k,
    # d≥k, and the exact value matters only for |y|≥2^k.
    d=min(k,((j-t)&-(j-t)).bit_length()-1) if j!=t else k
    z=set()
    for y,p in states:
        if y:m=oddpart(gcd(r-j,y))
        elif exit_j is not None:
            m=1 if j in exit_j else 3
        else:m=oddpart(abs(r-j)) if j!=r else 3
        for a,b in succ(y,p,j,d,m):
            if j<-1 and not(-6*(-j+6)<a<0):continue
            if j==-1 and not(-42<a<0):continue
            if limit>0 and j>=limit and a<=0:continue
            z.add((a,b))
    return z
def scan(r,t,H=45,L=120,k=12,exit_j=None,limit=0,trace=False,states=None):
    if states is None:states={(-x,p) for x in range(1,6*(H+7)) for p in [0,1]}
    for j in range(-H,L):
        if not states:return j,set()
        states=passcol(states,j,t,r,k=k,exit_j=exit_j,limit=limit)
        if trace and (len(states)<15 or j%10==0):
            print('%5d %4d'%(j+1,len(states)),sorted(states)[:14])
    return L,states
def best(r,hs=None,H=45,L=120,k=12,exit_j=None):
    if hs is None:hs=range(1-r%2,1<<k,2)
    opt=(L+1,10**6,-1)
    for t in hs:
        stop,states=scan(r,t,H,min(L,opt[0]),k,exit_j)
        opt=min(opt,(stop,len(states),t))
        if stop<=0:break
    return opt
