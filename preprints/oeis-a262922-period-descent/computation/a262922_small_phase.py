"""Dyadic projections near K=1 mod powers of two, K=0 at odd primes."""
from math import gcd
from fractions import Fraction as Fr
from functools import lru_cache
C=1<<30

def children(R,i,y,p,W,b=1):
    m=gcd(i//gcd(i,C),y);A=gcd(i+b,C)
    if p or A==1:
        if m==1:yield y+W*(i+R),(p+i+b+R)%2,1
        else:yield y//m,p,m
    else:
        for k in range(1,gcd(A,y).bit_length()):
            z=y//(m<<k)
            yield z,1,m<<k
            if 1<<k==A:yield z,0,m<<k

def signed(R,W,U=1500,low=18,positive=False):
    st={(f+(1<<k),p) for k in range((W*U).bit_length()) for f in (0,W*R) for p in (0,1)}
    if not positive:st|={(f-(1<<k),p) for k in range((W*low).bit_length()) for f in (0,W*R) for p in (0,1)}
    return st

def solution(R,E,b,W,y,p,P,S,y1,gs):
    if y<=0:return
    # lambda1 = A/(W*E) ; D=W*E. Only dyadic congruence is needed for the exact test.
    A=P*y-W*E*S;D=W*E
    if not 0<=A<=6*D or (A-y1)%W:return
    num=A;u=y1
    def v2(a):return abs(a)&-abs(a)
    for j,g in enumerate(gs+(0,),1):
        X=b*num+E*u
        if X%v2(D):return
        if not 0<=num<=6*D:return
        if num*(j+R-6)>=E*u+6*D:return
        if j<E and j*num==E*u:return
        if j==E:
            if X//v2(D)%2!=p:return
            yield Fr(A,D),Fr(y1,W),Fr(y,W*E),gs
            return
        if gcd(v2(j+b),X//v2(D))!=v2(g):return
        if g==1:num+=D;u+=W*(j+R)
        else:
            if num%g:return
            num//=g;u//=g

def walk(R,W,B=1500,b=1,L=160):
    dct={(x,p,1,0,x):() for x,p in signed(R,W,B)}
    cost=0;out={}
    for i in range(1,L+1):
        cost+=len(dct)
        if not dct or cost>1500000:break
        nxt={}
        if (i+b)%W==0 and (i+b)%(2*W)!=0:
            answers=[]
            for (y,p,P,S,y1),gs in dct.items():
                if y>0 and 0<=P*y-W*i*S<=6*W*i:
                    answers.extend(solution(R,i,b,W,y,p,P,S,y1,gs))
            if answers:out[i]=answers
        for (y,p,P,S,y1),gs in dct.items():
            for z,q,g in children(R,i,y,p,W,b):
                pp,ss=(P,P+S) if g==1 else (P*g,S)
                nxt[(z,q,pp,ss,y1)]=gs+(g,)
        dct=nxt
    return i,cost,out
if __name__=='__main__':
    from sys import argv
    for R in map(int,argv[1:]):
        for a in range(6):
            i,c,o=walk(R,2**a)
            print(R,a,i,c,'cases',[(e,len(z)) for e,z in o.items()][:35],flush=True)
